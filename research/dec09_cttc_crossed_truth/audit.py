"""Objective-sensitive flow audit on the existing CTTC same-budget substitution panel."""
from itertools import product
from collections import Counter,defaultdict
from fractions import Fraction
from pathlib import Path
from copy import deepcopy
import hashlib,json,re

BASE=Path(__file__).resolve().parent
LOCK='protocol-lock.sha256'
CAP=re.compile(r'f(433|708|2450)_snr(0|10|20)_QPSK')
RID=re.compile(r'[a-f0-9]{16}')
STAGE='ec55c0e41d31148d236a37461aff4e0a0fe74fe9'

def sha(b):
    return hashlib.sha256(b).hexdigest()

class Stop(ValueError): pass

def need(test,name):
    if not test: raise Stop(name)

def sources():
    manifest={}
    for l in (BASE/'sources.tsv').read_text().splitlines():
        key,commit,path=l.split('\t')
        need(key not in manifest,'duplicate source label')
        manifest[key]={'pinned_commit':commit,'path':path,'public_reference':
            f'https://github.com/20171806011/EM-FloatFormer/blob/{commit}/{path}'}
    d={}
    for l in (BASE/'source.sha256').read_text().splitlines():
        h,p=l.split()
        path=Path(p); key=path.stem
        need(path.parent==Path('source') and key not in d and key in manifest,'unexpected source')
        b=(BASE/path).read_bytes()
        need(sha(b)==h,'source SHA failed')
        manifest[key].update(sha256=h,bytes=len(b))
        d[key]=json.loads(b) if path.suffix=='.json' else b.decode()
    need(set(manifest)==set(d),'missing source link')
    return d,manifest

def exact_i(v):
    return type(v) is int and v in (0,1)

def clean_join(host,truth):
    need(set(host)=={'rows','query_ids','codebooks'} and host['query_ids']==[0,1,2],
         'host fields changed')
    need(set(truth)=={'rows','window_order'} and truth['window_order']==['minus','plus'],
         'two arm ordering or schema missing')
    hu={}; tj={}
    for h in host['rows']:
        need(set(h)=={'id','fold','cache1','cache2'} and isinstance(h['id'],str) and RID.fullmatch(h['id']) and h['id'] not in hu,
             'missing/duplicate/noncanonical host ID')
        hu[h['id']]=h
        b=host['codebooks'].get(h['fold'],{})
        need(set(b)=={'1','2'} and exact_i(h['cache1']) and
             type(h['cache2']) is int and h['cache2'] in range(4),'missing/nonbinary pre-read code')
        need(all(len(b[str(i)])==2**i and
                 all(len(x)==3 and all(exact_i(f) for f in x) for x in b[str(i)]) for i in (1,2)),
             'cache codebook schema')
    for t in truth['rows']:
        need(set(t)=={'id','target_positive_I','correct'} and isinstance(t['id'],str) and RID.fullmatch(t['id']) and t['id'] not in tj,
             'missing/duplicate/noncanonical adjudication ID')
        need(len(t['target_positive_I'])==len(t['correct'])==3 and all(exact_i(x) for x in t['target_positive_I']) and
             all(type(pair) is list and len(pair)==2 and all(exact_i(x) for x in pair) for pair in t['correct']),
             'missing/malformed target or correctness marker')
        tj[t['id']]=t
    need(set(tj)==set(hu),'non-identical opaque host/adjudication ID domains')
    need(len(hu)==11*32 and set(host['codebooks'])=={h['fold'] for h in hu.values()},
         'missing groups or capture metadata')
    groups=Counter(h['fold'] for h in hu.values())
    need(len(groups)==11 and all(v==32 for v in groups.values()),'published panel denominator mismatch')
    return hu,tj,groups

def provenance(d):
    a=d['routing']; b=d['routing_data']
    for text, pieces in [(a,['tr, te = fit(old, held, diff)','b = choose_book(tr, bits)','msg = encode(te, b)',
                            'target_positive_I=truth[i]','correct=payoff[i]','stage9-routing/{fold}/{i}']),
                         (b,['predictions = (payload[:, :, None] * estimates.conj()).real >= 0',
                             'predictions == truth[:, :, None]',
                             'samples[:, 4:6] / tx[:, 4:6]',
                             'samples[:, 6:], tx[:, 6:].real > 0',
                             '[(0, 160_000), (334_096, 455_000)]','source_QPSK.dat',
                             '[0, 16, 20, 24, 126, 127, 135, 167, 199]'])]:
        need(all(k in text for k in pieces),'missing independently keyed binary same-target producer statement')
    need('martingale' in d['crossed_truth_theorem'] and
         'Two View' not in d['routing_protocol'],'unexpected source regime')
    need('5,472' in d['cttc_prior'] and 'causal_sync' in d['sdr_readiness'],
         'adjacent sources not verified')

def safe_group(g,w,x):
    return [[sum(x[2*g+m][p] for m in (0,1)) for p in (0,1)],
            [sum(w[2*g+m][p] for m in (0,1)) for p in (0,1)]]

def positivity(lo,hi):
    if lo==hi:
        return 'identified_positive' if lo>0 else 'identified_negative' if lo<0 else 'identified_zero'
    if lo>0:return 'positive_all_completions_value_not_identified'
    if hi<0:return 'negative_all_completions_value_not_identified'
    if lo==0:return 'nonnegative_but_strict_gain_not_identified'
    if hi==0:return 'nonpositive_never_strict_gain'
    return 'sign_reversal_negative_to_positive_feasible'

def audit_panel(rows):
    # row id = 2*precache + minus hard response, column id = plus hard response
    w=[[0,0] for _ in range(4)]
    x=[[0,0] for _ in range(4)]
    real_diff=[0,0]
    acc=[0,0]
    for g,m,p,t,cm,cp in rows:
        rid=2*g+m
        w[rid][p]+=1; x[rid][p]+=t
        need(int(p==t)==cp and int(m==t)==cm,'truth inversion incompatible with source markers')
        delta=cp-cm
        need(delta==(p-m)*(2*t-1),'same-target difference identity')
        real_diff[g]+=delta
        acc[0]+=cm;acc[1]+=cp
    r=[sum(t) for t in x]
    c=[sum(x[i][j] for i in range(4)) for j in (0,1)]
    lo=[max(0,r[i]-w[i][0]) for i in range(4)]
    hi=[min(r[i],w[i][1]) for i in range(4)]
    # Every row has two columns. Enumerate one cell per row; its complement is forced.
    all_z=[z for z in product(*(range(l,h+1) for l,h in zip(lo,hi))) if sum(z)==c[1]]
    actual=tuple(x[i][1] for i in range(4))
    need(bool(all_z) and actual in all_z,'inconsistent feasible table')
    actual0=sum(actual[:2])
    locked=[z for z in all_z if sum(z[:2])==actual0]
    co=[]
    pooled=[]
    def gain(g,z):
        # Exact orientation also calculated directly independently below.
        return sum((p-m)*(2*(z[i] if p else r[i]-z[i])-w[i][p])
                   for m in (0,1) for i in [2*g+m] for p in (0,1))
    for z in all_z:
        pooled.append(gain(0,z)+gain(1,z))
    need(min(pooled)==max(pooled)==acc[1]-acc[0],'pooled accuracy not identified from exact same-label margins')
    for g in (0,1):
        sel=[2*g,2*g+1]; other=[2*(1-g),2*(1-g)+1]
        n=sum(w[i][p] for i in sel for p in (0,1))
        mcorrect=w[sel[0]][0]+w[sel[0]][1]-r[sel[0]]+r[sel[1]]
        base=n-sum(w[i][1] for i in sel)-sum(r[i] for i in sel)-mcorrect
        low_z=max(sum(lo[i] for i in sel),c[1]-sum(hi[i] for i in other))
        high_z=min(sum(hi[i] for i in sel),c[1]-sum(lo[i] for i in other))
        cand=[gain(g,z) for z in all_z]
        unlock=[gain(g,z) for z in locked]
        need([min(cand),max(cand)]==[base+2*low_z,base+2*high_z],
             'sharp endpoint certificate differs from complete enumeration')
        need(min(unlock)==max(unlock)==gain(g,actual)==real_diff[g],
             'targeted subtotal or independent exact paired gain check failed')
        gg={
          'pre_read_cache1':g,'denominator':n,'minus_correct':mcorrect,'plus_correct':mcorrect+real_diff[g],
          'crossed_truth_gain_numerator':real_diff[g],'coarsened_gain_numerator_endpoints':[min(cand),max(cand)],
          'coarsened_subtotal_endpoints':[low_z,high_z],
          'gain_sign_support':'empty_group_undefined' if not n else positivity(min(cand),max(cand)),
          'strict_gain_ruled_out_before_subtotal': (max(cand)<=0) if n else None,
          'strict_gain_ruled_in_before_subtotal': (min(cand)>0) if n else None,
          'gain_numerator_after_single_audited_count':unlock[0],
        }
        if n:
            gg['actual_gain_as_fraction']=str(Fraction(real_diff[g],n))
            gg['coarsened_fraction_endpoints']=[str(Fraction(min(cand),n)),str(Fraction(max(cand),n))]
        co.append(gg)
    return {
      'counts_by_sorted_rows_cache_then_minus_and_cols_plus_0_1':w,
      'positive_TX_row_margins':r,'positive_TX_col_margins_pooled_over_cache':c,
      'full_crossed_truth_aggregate_counts':x,
      'coarsened_feasible_truth_table_count':len(all_z),
      'coarsened_total_accuracy_gain_numerator':pooled[0],
      'one_audited_count_TX_positive_plus_positive_cache0':actual0,
      'truth_table_count_after_one_audited_subtotal':len(locked),
      'pre_read_cache_groups':co,
    }

def adjacent_sdr_readiness(d):
    r=d['sdr_results']['natural_unmodified_arm']['cttc_x310']
    modes=r['by_sync_mode']
    need(set(modes)=={'causal_sync','offline_upper_bound'},'missing Stage 10 sync mode metadata')
    need(all(set(x['per_capture'])==set(r['sync_causality_audit']) and len(x['per_capture'])==9 for x in modes.values()),
         'Stage 10 aggregate grouping changed')
    methods={'frozen_old','new_pilot_only','u5_safe_gated','swapped_old_control',
             'ungated_phase_track','constant_abstain'}
    fieldsets=set()
    for m in modes.values():
        for cap,s in m['per_capture'].items():
            need(CAP.fullmatch(cap) and set(s['models'])==methods and s['n_bits']==4*s['n_packets'],
                 'Stage 10 payload length or denominator changed')
            for v in s['models'].values():
                need(type(v['bits']) is int and v['bits']==s['n_bits'],'aggregate bit count mistaken for labels')
                fieldsets.add(tuple(sorted(v.keys())))
    need(len(fieldsets)==1,'unexpected aggregate score result fields')
    def named(x):
        if isinstance(x,dict):
            yield from x
            for v in x.values(): yield from named(v)
        if isinstance(x,list):
            for v in x: yield from named(v)
    need(not ({'packet_id','probs','target_positive_I','transition_cells','pre_read_group'}&set(named(r))),
         'a probability/ID export is now available: inspect exact support formally')
    e=d['sdr_operator']; sc=d['sdr_paired_score']
    need(all(t in e for t in ['p_old = qpsk_bit0_probs(v.rx_payload','p_new = qpsk_bit0_probs(v.rx_payload',
                             'p_u5 = qpsk_bit0_probs(v.rx_payload','"packet_id": v.packet_id',
                             '"decision_cutoff": dict(v.decision_cutoff)','"probs": {']),
         'Stage 10 emitted score shape/causality changed')
    need('truth_pkts[r["packet_id"]]["bits"]' in sc and 'r["probs"][m]' in sc,
         'Stage 10 truth join no longer supported even by scorer source')
    return {'source_scope':'Step1B SDR aggregate and function source only, separate from native Qwen; no emit/isolated-truth rows accessed',
        'sync_modes':{k:{'captures':len(v['per_capture']),
                         'published_nine_capture_packet_count':sum(t['n_packets'] for t in v['per_capture'].values()),
                         'scored_bit_count':sum(t['n_bits'] for t in v['per_capture'].values())} for k,v in modes.items()},
        'per_model_per_capture_fields':list(next(iter(fieldsets))),
        'published_summary_has_row_scores_crossed_truth_or_pre_read_groups':False,
        'producer_supports_packet_keyed_probability_vectors_in_its_emission':True,
        'scorer_source_has_packet_id_to_transmitted_bit_vector_join':True,
        'frozen_old_probability_also_requires_later_mandatory_payload':True,
        'exact_crosswalk_to_stage9a_panel_in_inspected_aggregate':False,
        'status':'AGGREGATE_BLOCKED_FROM_CROSSED_PROBABILITY_FLOW_AND_AS_ACQUIRED_PREFIX_TIMING'}

def audit(d,manifest):
    lock,rel=(BASE/LOCK).read_text().split()
    need(rel=='PROTOCOL.md' and sha((BASE/rel).read_bytes())==lock,'prospective analysis contract changed')
    provenance(d)
    hu,tj,counts=clean_join(d['routing_host'],d['routing_truth'])
    P=defaultdict(list)
    for rid,h in hu.items():
        if not CAP.fullmatch(h['fold']):continue
        source=tj[rid]
        for j in d['routing_host']['query_ids']:
            t=source['target_positive_I'][j]
            c_m,c_p=source['correct'][j]
            minus=t if c_m else 1-t
            plus=t if c_p else 1-t
            P[(h['fold'],j)].append([h['cache1'],minus,plus,t,c_m,c_p])
    need(len(P)==27 and all(len(g)==32 for g in P.values()),'changed CTTC groups')
    R={}; count=Counter(); pool=Counter()
    for (cap,q),rr in sorted(P.items()):
        a=audit_panel(rr); R.setdefault(cap,{})[str(q)]=a
        count['parent_query_panels']+=1
        count['nonunique_cross_tables_coarsened']+=a['coarsened_feasible_truth_table_count']>1
        count['nonunique_cross_tables_after_one_count']+=a['truth_table_count_after_one_audited_subtotal']>1
        count['panels_with_nonidentified_cache_group_gain']+=any(
            g['coarsened_gain_numerator_endpoints'][0]!=g['coarsened_gain_numerator_endpoints'][1] for g in a['pre_read_cache_groups'])
        count['panels_with_a_cache_group_strict_sign_reversal_possible']+=any(
            g['gain_sign_support']=='sign_reversal_negative_to_positive_feasible' for g in a['pre_read_cache_groups'])
        pool['cache_group_accuracy_gain_count_sum']=pool.get('cache_group_accuracy_gain_count_sum',0)+a['coarsened_total_accuracy_gain_numerator']
        for g in a['pre_read_cache_groups']:
            count['cache_groups_total_predeclared']+=1
            count[g['gain_sign_support']]+=1
            if not g['denominator']:continue
            count['cache_groups_nonempty']+=1
            count['strict_improvement_decision_ambiguous_before_group_subtotal']+=not(
                g['strict_gain_ruled_out_before_subtotal'] or g['strict_gain_ruled_in_before_subtotal'])
            count['gain_numeric_unidentified_before_group_subtotal']+=(
                g['coarsened_gain_numerator_endpoints'][0]!=g['coarsened_gain_numerator_endpoints'][1])
            count['actual_strict_improvement_strata']+=g['crossed_truth_gain_numerator']>0
            count['actual_harm_strata']+=g['crossed_truth_gain_numerator']<0
            count['actual_equal_strata']+=g['crossed_truth_gain_numerator']==0
            pool['paired_queries']+=g['denominator']
            pool['fixed_minus_correct']+=g['minus_correct']
            pool['fixed_plus_correct']+=g['plus_correct']
    need(pool['paired_queries']==864 and pool['fixed_plus_correct']-pool['fixed_minus_correct']==
         pool['cache_group_accuracy_gain_count_sum'],'mismatched CTTC recorded counts')
    mutants={}
    for name,change in [
      ('unknown action order',lambda a,b:b.update(window_order=['plus','minus'])),
      ('missing marker',lambda a,b:b['rows'][0]['correct'][0].pop()),
      ('nonbinary marker',lambda a,b:b['rows'][0]['correct'][0].__setitem__(0,2)),
      ('lost label',lambda a,b:b['rows'][0]['target_positive_I'].pop()),
      ('duplicate/crossed packet ID',lambda a,b:b['rows'][0].update(id=b['rows'][1]['id'])),
      ('missing pre-read group key',lambda a,b:a['rows'][0].pop('cache1')),
    ]:
        a,b=deepcopy(d['routing_host']),deepcopy(d['routing_truth'])
        change(a,b)
        try: clean_join(a,b)
        except Stop as e: mutants[name]=str(e)
        else: raise Stop('allow-list permitted a broken record: '+name)
    return {
      'status':{'equal_budget_fixed_pilot_substitution_cross_truth':'SUPPORTED_ON_ARCHIVED_ALIGNMENT',
                'sequential_pre_read_vs_after_read_probability_flow':'BLOCKED_NO_PAIRED_TARGET_FORECASTS',
                'fresh_sensor_commitment_or_unseen_capture_route':'NOT_ESTABLISHED'},
      'bit_outcome_scope':'binary transmitted I sign at same archived target, both scored alternatives after their own single-pilot read',
      'groups_scope':'cache1 coded within capture; do not transfer labels or train a new policy from these outcomes',
      'protocol_lock_sha256':lock,'source_pins':manifest,'all_published_packet_groups':dict(sorted(counts.items())),
      'shared_binary_trial_missing_or_malformed_markers':0,'negative_manifest_guards_checked':mutants,
      'separate_stage10_sdr_aggregate_support':adjacent_sdr_readiness(d),
      'scoped_summary':dict(count),'pooled_descriptive_only':dict(pool),
      'strata_by_capture_and_query':R,
    }

if __name__=='__main__':
    print(json.dumps(audit(*sources()),sort_keys=True,indent=2,allow_nan=False))
