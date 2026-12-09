"""Reconcile published aggregate counterfactuals, never pool incompatible metrics."""
import argparse, hashlib, json, re
from copy import deepcopy
from pathlib import Path

BASE=Path(__file__).resolve().parent
ACTIONS={'describe_published','readout_causality','independent_physical_truth',
         'matched_consumption','same_offered_interface','shared_score_context','independent_replication','pool_score',
         'common_three_way_blind','physical_generalization'}
UNKNOWN='not established by the pinned aggregate'
NONE='not part of this contrast'
H64=re.compile(r'^[0-9a-f]{64}$')

class Closed(ValueError): pass
def need(ok, error):
    if not ok: raise Closed(error)
def keys(x, fields):
    return isinstance(x,dict) and set(fields)<=set(x)
def digest(b): return hashlib.sha256(b).hexdigest()
def jsonfmt(x): return json.dumps(x,sort_keys=True,indent=2,allow_nan=False)+'\n'

def read_sources():
    contents,pins={},{}
    for line in (BASE/'pinned_sources.tsv').read_text().splitlines():
        name,commit,path=line.split('\t')
        need(name not in pins and re.fullmatch(r'[0-9a-f]{40}',commit),'bad source pin')
        pins[name]={'path':path,'commit':commit,
                    'link':f'https://github.com/20171806011/EM-FloatFormer/blob/{commit}/{path}'}
    for line in (BASE/'source.sha256').read_text().splitlines():
        want,f=line.split()
        p=Path(f)
        need(p.parent==Path('source') and p.stem in pins and H64.fullmatch(want),'unexpected source')
        need(p.stem not in contents and p.suffix in ('.md','.json'),'duplicate/unexpected payload')
        b=(BASE/p).read_bytes()
        need(digest(b)==want,'source-hash mismatch')
        contents[p.stem]=json.loads(b) if p.suffix=='.json' else b.decode()
        pins[p.stem]['raw_sha256']=want
    need(set(pins)==set(contents),'missing pinned sources')
    return contents,pins

def cov(parent,kept,n,reason='none'):
    return {'parent':parent,'eligible':n,'scored':kept,'excluded':n-kept,'exclusion':reason}

def arm(name,mode,consumed):
    return {'id':name,'execution':mode,'consumption':consumed}

def row(code,sources,study,scope,oracle,arms,budget,coverage,parents,fit,
        claims,blocks,results,*,endpoint,hosts=False,lineage_verified=False,session_map=True):
    return {'id':code,'sources':sources,'study':study,'evidence_class':scope,
            'endpoint':endpoint,'result':results,'oracle':oracle,'arms':arms,'budget':budget,
            'coverage':coverage,'held_parents':parents,'fit_parents':fit,
            'per_run_lineage_verified':lineage_verified,'host_observed':hosts,
            'group_sizes_reported':session_map,'identified':claims,'not_identified':blocks}

def fmtbud(wire,state,pre,q,choices,scorer,kind):
    return {'native_wire':wire,'persisted_state':state,'prequery':pre,'question_or_calibration':q,
            'allowed_postreveal':choices,'scorer_only':scorer,'comparison_kind':kind}

def fmtoracle(kind,source,cannot):
    return {'kind':kind,'adjudicates':source,'does_not_adjudicate':cannot}

def make(d,p):
    g=d['stage_native_aggregate']['gate1_blind_adjudication']
    v=d['stage_verdict']['three_independent_verdicts']['verdict_3_qwen4b_causal_dynamic_operator']
    m=d['stage_native_aggregate']['model']
    need(g['n']==256 and g['verdict']=='FAIL_GATE1' and v['gate1_status']=='FAIL_GATE1' and v['status'].endswith('GATE1_STOP') and
         'Qwen' in m['model_id'] and m['strict_isolation_passed'] is True,'native provenance or verdict')
    overlap=re.search(r'Only\s+\*\*(\d+)/(\d+)\*\*\s+Gate 1 swaps preserve both status bytes',d['stage_overlap'])
    need(overlap and (int(overlap[1]),int(overlap[2]))==(58,256),'matched-status count')
    need('GATE1_STOP' in d['stage_gate'],'missing pinned STOP receipt')
    aa={}
    for a in ('S3','A5_swapped','A5_erased_keep_flags','A5_erased','A3'):
        rr=g['all_13_arms_blind'][a]
        need(rr['n']==g['n'] and rr['full_correct']+rr['format_failures']<=rr['n'],'native denominator')
        aa[a]={k:rr[k] for k in ('n','full_correct','ans_correct','format_failures')}
    stage=row('stage10_gate1',['stage_gate','stage_overlap','stage_native_aggregate','stage_verdict'],
              'stage10','historical_native_host',
              fmtoracle('native_packet_rule','blind protocol truth and A3 on canonical packet; original-record and donor truth distinct',
                        'verified raw capture lineage or a physically sourced full-status counterfactual'),
              [arm(a,'direct_rule' if a=='A3' else 'native_frozen_host',
                   'one declared 34-byte native viewport; intervention varies by arm; actual internal cache not metered')
               for a in aa],
              fmtbud('34-byte wire, 32 physical + 2 full status','not an audited memory cap','published native packet plus query',
                     'Qwen3.5-4B frozen backbone with trained local gate; report separate from A3',
                     'no optional measurement', 'protocol truth and format check', 'archived_protocol_arms'),
              [cov('stage10:gate1_opaque_panel',256,256,'format failures retained as failures')],None,None,
              ['official Gate 1 stop for this host/protocol','historical packet-erasure and whole-donor response contrasts'],
              ['complete status-matched single-coordinate effect', 'independently calibrated lab/RF truth', 'general host limitation'],
              {'verdict':'GATE1_STOP','full_status_matched_swaps':[58,256],'arm_metrics':aa,
               'model':m['model_id'],'checkpoint':m['revision'],
               'donor_dual_truth':{'full_correct_against_original':aa['A5_swapped']['full_correct'],
                  'full_correct_against_donor':g['a5_swapped_dual_scoring']['vs_counterfactual_donor_truth']['full_correct']}},
              endpoint='exact native output incl. grammar',hosts=True,session_map=False)

    s=d['stage_shape']
    need(s['sealed_gate_rows_read']==0 and s['dev_rows_read']==256 and len(s['cases'])==4 and
         s['matched_main_contrasts']==[[2],[2]] and s['nuisance_only_contrasts']==[[4,5],[4,5]] and
         s['safe_side_and_status_same_in_4'] and s['exact_reencoded_parent_bytes'] and
         set(s['manifest_tracks_have_no_qwen_record_join'])=={'csi','sdr'} and
         s['readiness']['original_acquisition_contrast_ready'] is False,'shape synthetic extent')
    shape=row('stage10_native_shape',['stage_shape'],'stage10','codec_synthetic_dev',
              fmtoracle('synthetic_dual_calculation','native frozen U5/A3 arithmetic checked against separate signed-integer predicate',
                        'observed RF event, missing host response or source-linked shape producer'),
              [arm('matched_shape','model_free_native_codec','exact 34-byte wire; old coordinate intervention; identical safe vector and full flags'),
               arm('irrelevant_nuisance','model_free_native_codec','same wire width, matched nuisance-only change')],
              fmtbud('34-byte native carrier',NONE,'one dev seed and controlled preimage, no source-file join','same P1 in all four cells',
                     'no reads', 'construction and signed predicate', 'synthetic_control'),
              [cov('stage10:dev_synthetic_four_cells',4,4)],None,None,
              ['valid fixed-status on-wire relevant/irrelevant contrast','non-neural typed oracle can return distinct answers'],
              ['any host behavior', 'acquisition realism', 'physical provenance'],
              {'target_pair_count':2,'nuisance_pair_count':2,'wire_target_changed_positions':[2],
               'equal_safe_bytes_and_full_flags':True,'host_run_count':0},endpoint='wire-level controlled feasibility')

    py,pc=d['powder'],d['powder_commit']
    need(py['commit_sha256']==p['powder_commit']['raw_sha256'] and
         pc['state_bytes_per_arm']==15 and pc['fixed_threshold']==.9 and
         py['result']=='NO_GO' and py['no_receiver_truth_read_before_commit'],'POWDER freeze/cap')
    need(set(py['campaigns'])==set(pc['campaigns'])=={'2022-04-25','2022-11-23'},'POWDER fold identity')
    px,pcov,ph,pf,all_sha={},[],[],{},set()
    for date,cc in sorted(pc['campaigns'].items()):
        ca=py['campaigns'][date]
        need(cc['held_day']==date and cc['fit_day']==ca['fit_day'] and date!=cc['fit_day'] and
             ca['archive_same_day_record_keys_reused_across_parents']==0,'POWDER same-fold leakage')
        namehash={i:pr['member_sha256'] for i,pr in cc['parents'].items()}
        need(set(namehash)=={pr['id'] for pr in ca['entire_held_parents']} and
             len(namehash)==ca['parent_count'] and len(set(namehash.values()))==len(namehash) and
             not(set(namehash.values())&all_sha),'POWDER missing/overlap parent')
        all_sha.update(namehash.values())
        need(ca['target_forecasts']==sum(u['target_forecasts'] for u in ca['entire_held_parents'])==
             6*ca['suffix_records'],'POWDER common denominator')
        for q in ca['entire_held_parents']:
            name=q['id']; r=cc['parents'][name]
            prefix=r['prefix_keys']
            need(len(prefix)==8 and prefix==sorted(set(prefix)) and prefix[-1]==r['decision_key'] and
                 r['decision_key']<q['oldest_score_key'],'POWDER prefix/read chronology')
            need(H64.fullmatch(namehash[name]) and q['target_forecasts']==6*q['n_suffix_records'],'POWDER lineage')
            h=f'powder:member:{namehash[name]}'
            ph.append(h); pf.setdefault(cc['fit_day'],[]).append(h)
            pcov.append(cov(h,q['target_forecasts'],q['target_forecasts']))
        px[date]={'full_parents':ca['parent_count'],'forecasts':ca['target_forecasts'],
                  'avg_mse_archive_RSS_squared':{k:ca['episode_equal_mse'][k] for k in
                    ['fixed','routed','cache','same_route_previous_key']},
                  'fixed_regression_parent_count':int(sum(q['routed_minus_fixed']>0 for q in ca['entire_held_parents'])),
                  'cache_regression_parent_count':int(sum(q['routed_minus_cache']>0 for q in ca['entire_held_parents']))}
    used_p={'visible':'8×6 indexed processed RSS; fit opposite date only','persisted_bytes':15,
            'later_scalar_reads':1,'scalar_unit':'uncalibrated archive RSS'}
    powder=row('powder_routing',['powder','powder_commit'],'powder','whole_parent_archive_replay',
               fmtoracle('held_recorded_target','same recorded target-receiver suffix scalar under same archive key',
                         'simultaneity of independent hardware clocks or external physical quantity'),
               [arm('fixed','model_free',dict(used_p)),arm('routed','model_free',dict(used_p))],
               fmtbud('not a native wire test',15,'48 processed RSS scalars; no held suffix exposed','frozen common slope table',
                      'one non-target source scalar per isolated target','target suffix value','equal_declared_cost'),
               pcov,ph,[],['two routing policies compared at fixed recorded information budget',
                          'date mean benefit insufficient for universal per-parent no-harm'],
               ['synchronized fresh measurement', 'energy comparison', 'query-general host ability'],
               {'verdict':py['result'],'by_date':px,
                'each_fold_fits_other_date':pf,'folds_reuse_the_other_fold_as_training':True},
               endpoint='per-parent weighted RSS MSE',lineage_verified=True)
    powder_cache=row('powder_cache_reference',['powder','powder_commit'],'powder','whole_parent_archive_replay',
               powder['oracle'],
               [arm('routed','model_free',dict(used_p)),
                arm('keep_cache','model_free',dict(used_p,later_scalar_reads=0))],
               fmtbud('not a native wire test',15,'same 48 processed RSS scalars','same retained record and score panel',
                      'routed has one, cache ablates it','target suffix value','offered_context_read_ablation'),
               pcov,ph,[],['same targets, measurable optional-read harm under this policy'],
               ['equal consumed reads','new-capture freshness','universal avoid-reading claim'],
               {'by_date':px,'cache_worse_for_routed_parents':sum(x['cache_regression_parent_count'] for x in px.values())},
               endpoint='per-parent weighted RSS MSE',lineage_verified=True)

    dr,ds=d['dcxx'],d['dcxx_split']
    need(dr['source_manifest_sha256']==ds['source_manifest_sha256'] and
         len(set(ds['north_channels'])&set(ds['south_channels']))==0 and
         len(ds['north_channels'])==len(ds['south_channels'])==32 and ds['dc31_south_reduction_count']==0 and
         {'dc32','dc42'}==set(dr['held_view_readiness_and_results']) and {'dc31','dc41'}==set(dr['fit_quality_n']) and
         sum(ds['frames_per_parent'].values())==ds['frames_with_both_crcs_checked']==128,'DICHASUS leakage/joins')
    dparent=lambda k:'darus-3831:'+k
    di,dh,df,dcov={},[],list(map(dparent,sorted(dr['fit_quality_n']))),[]
    for k,t in sorted(dr['held_view_readiness_and_results'].items()):
        n=ds['frames_per_parent'][k]
        need(t['coverage_pass'] and t['eligible_ordinal_groups']==8 and t['n_eligible']+t['n_excluded']==n,
             'DICHASUS coverage')
        dcov.append(cov(dparent(k),t['n_eligible'],n,'position support only' if t['n_excluded'] else 'none'))
        dh.append(dparent(k))
        di[k]={'rmse_relative_dB':{a:t['metrics'][a]['RMSE'] for a in
                                   ['position_only','north_residual','north_residual_shuffled','shared_additive']},
               'eight_ordinal_groups_covered':True,'ranking_eligibility':[
                   t['paired_rank_retained'],t['paired_rank_before_near_ties']],
               'nonchronological_steps':t['nonincreasing_time_step_in_archive_excerpt']}
    use_n={'geometry':'same visible pose','north_power_scalars':1,'north_summary':'same-record or locked permutation'}
    do=fmtoracle('held_sensor_view','same-frame South relative log power, independent of prediction input',
                 'calibrated phase, absolute power, new hardware, or obstacle cause')
    dv=row('dichasus_matched_vs_shuffled',['dcxx','dcxx_split'],'dichasus','held_parent_excerpt',
           do,[arm('north_residual','model_free',dict(use_n)),
               arm('north_residual_shuffled','model_free',dict(use_n))],
           fmtbud('no native shared wire cap',UNKNOWN,'shared fit/reference table and held pose',
                  'same fixed open-fit residual regressor',
                  'one scalar from same or frozen shuffled North view','held South same-frame power','equal_declared_cost'),
           dcov,dh,df,['packet pairing matters on blocker excerpt but not on the open repeat'],
           ['whole-record score','RF clock or phase cause','independent environments as replicates'],
           {'verdict':dr['verdict'],'by_parent':di},endpoint='South relative log power RMSE',lineage_verified=True)
    dg=row('dichasus_position_reference',['dcxx','dcxx_split'],'dichasus','held_parent_excerpt',
           do,[arm('north_residual','model_free',dict(use_n)),
               arm('position_only','model_free',dict(use_n,north_power_scalars=0,north_summary='none'))],
           fmtbud('no native shared wire cap',UNKNOWN,'same visible pose and fitting representations',
                  'fixed pose-only reference or fixed positive-information model',
                  'one North scalar vs no North scalar','held South same-frame power','offered_context_read_ablation'),
           dcov,dh,df,['extra North scalar failed to beat pose-only on either locked excerpt'],
           ['matched consumed budget','failure of all transfer algorithms','calibrated absolute phase'],
           {'verdict':dr['verdict'],'by_parent':di},endpoint='South relative log power RMSE',lineage_verified=True)

    mr,mm=d['mcpd'],d['mcpd_meta']
    need(mr['prediction_sha256_before_truth_join']=='5154f570fb434a2d299dd8e574c05ef2f07290bcd5226034072b135f7e348597'
         and mr['held_setups']==['2','3'] and mr['phase_repair_gate'] and mr['residual_model_budget_gate'],
         'MCPD precommitted endpoints')
    mi,mh,mcov={},[],[]
    for h in mr['held_setups']:
        rr,ss=mr['by_group'][h],mm['source_groups'][h]
        k=f'mcpd-18153931:{ss["member_sha256"]}'
        need(H64.fullmatch(ss['member_sha256']) and rr['coverage_pass'] and
             rr['eligible_sweeps']==rr['source_declared_sweeps']==ss['published_twcfr_exact_pairs']==
             ss['accepted_count']==ss['declared_number'] and not ss['excluded'] and
             rr['matched_power_check_max_pointwise_relative_amplitude_difference']<=5e-16,'MCPD matching/coverage')
        mh.append(k); mcov.append(cov(k,ss['accepted_count'],ss['declared_number']))
        cor=rr['arms']['correct_pair']
        mi[h]={'physical_distance_m':rr['truth_line_of_sight_m'],'sweeps':rr['eligible_sweeps'],
               'coherence_medians':{a:t['adjacent_phase_coherence']['median'] for a,t in rr['arms'].items()},
               'odd_frequency_normalized_squared_loss_medians':
                  {a:cor[a]['median'] for a in ('one_term_odd_nmse_sq','three_term_odd_nmse_sq')},
               'range_hits_within_0p75m':[cor['one_term_range_hits'],cor['three_term_earliest_range_hits']]}
    full_in={'directional_CFR_complex_samples':320,'selectable_read':NONE}
    mphase=row('mcpd_phase',['mcpd','mcpd_meta'],'mcpd','paired_same_record_processing',
               fmtoracle('predeclared_manipulation','publisher conjugation convention and within-sweep adjacent coherence',
                         'absolute phase, range correctness, or independent metrology'),
               [arm(a,'model_free',dict(full_in)) for a in
                ('correct_pair','wrong_conjugation','reverse_amplitude_only')],
               fmtbud('not a shared native wire',NONE,'160 complex per physical direction per matched exchange',
                      'exact same two sweeps, equal pointwise magnitudes','no selectable reread',
                      'none for coherence; convention from publisher','equal_declared_cost'),
               mcov,mh,[],['correct handling raises phase consistency relative to equal-magnitude controls'],
               ['independent range truth', 'physical generalization or new acquisitions'],
               {k:{q:r[q] for q in ('sweeps','coherence_medians')} for k,r in mi.items()},
               endpoint='lag-one phase coherence',lineage_verified=True)
    fit_input={'fit_corrected_CFR_complex_tones':80,'directional_contributors':160}
    fix_b=fmtbud('not a native shared wire',NONE,'matched exchange with fixed inversion','one or three fitted terms; same input, different model capacity',
                'no selectable reread','80 odd CFR tones or independent archive geometry, different scores','equal_declared_cost')
    mfit=row('mcpd_prediction',['mcpd','mcpd_meta'],'mcpd','paired_same_record_processing',
             fmtoracle('held_frequency','same sweep withheld odd CFR tones after fixed conjugation',
                       'independent capture, true propagation paths or absolute range'),
             [arm('one_term','model_free',dict(fit_input)),arm('three_terms','model_free',dict(fit_input))],
             mcfix(fix_b,'80 held odd corrected tones'),
             mcov,mh,[],['fixed richer model predicts unconsumed frequencies better after correcting frame'],
             ['number of true paths','generalization to unseen hardware or app','independent new physical observations'],
             {k:{q:r[q] for q in ('sweeps','odd_frequency_normalized_squared_loss_medians')} for k,r in mi.items()},
             endpoint='odd-tone normalized squared complex prediction error',lineage_verified=True)
    mrange=row('mcpd_external_range',['mcpd','mcpd_meta'],'mcpd','paired_same_record_processing',
             fmtoracle('published_external_geometry','separately declared physical fixture separation; fixed documented 1.8 m correction',
                       'individual reflection attribution; separate calibration receipt not released'),
             [arm('one_term','model_free',dict(fit_input)),arm('three_terms','model_free',dict(fit_input))],
             mcfix(fix_b,'external physical separation (not allocated to predictor)'),
             mcov,mh,[],['better spectral fit did not rescue 4-m physical range on these groups'],
             ['independent campaign replication','ground truth for specific reflection','causal exclusivity of residual error'],
             {k:{q:r[q] for q in ('sweeps','physical_distance_m','range_hits_within_0p75m')} for k,r in mi.items()},
             endpoint='independent separation ±0.75 m yes/no',lineage_verified=True)
    return [stage,shape,powder,powder_cache,dv,dg,mphase,mfit,mrange]

def mcfix(b,s):
    return dict(b,scorer_only=s)

def validate(board):
    """Reject loss of denominators/provenance or inflation of identity and modality."""
    support={
      'historical_native_host': {'native_packet_rule'}, 'codec_synthetic_dev': {'synthetic_dual_calculation'},
      'whole_parent_archive_replay': {'held_recorded_target'}, 'held_parent_excerpt': {'held_sensor_view'},
      'paired_same_record_processing': {'predeclared_manipulation','held_frequency','published_external_geometry'},
    }
    needs=(
      'id sources study evidence_class endpoint result oracle arms budget coverage held_parents fit_parents '
      'per_run_lineage_verified host_observed group_sizes_reported identified not_identified'
    ).split()
    for r in board:
        need(keys(r,needs),'missing row field')
        need(r['sources'] and r['identified'] and r['not_identified'] and isinstance(r['result'],dict),
             'missing source or claim scope')
        need(keys(r['budget'],('native_wire persisted_state prequery question_or_calibration allowed_postreveal scorer_only comparison_kind').split()) and
             all(v is not None and v!='' for v in r['budget'].values()),'missing budget')
        o=r['oracle']
        need(keys(o,['kind','adjudicates','does_not_adjudicate']) and o['adjudicates'] and o['does_not_adjudicate'] and
             o['kind'] in support.get(r['evidence_class'],set()),'oracle class incompatible with receipts')
        c=r['coverage']
        need(len(c)>0 and len({z.get('parent') for z in c})==len(c),'coverage missing/duplicate groups')
        for g in c:
            need(keys(g,['parent','eligible','scored','excluded','exclusion']) and g['parent'] and g['exclusion'] and
                 all(type(g[k]) is int for k in ['eligible','scored','excluded']) and
                 g['eligible']>0 and 0<=g['scored']<=g['eligible'] and
                 g['scored']+g['excluded']==g['eligible'],'denominator mismatch')
        pm=r['held_parents']
        if r['per_run_lineage_verified']:
            need(pm is not None and len(pm)==len(set(pm)) and set(pm)=={z['parent'] for z in c} and
                 r['fit_parents'] is not None and not (set(pm)&set(r['fit_parents'])),'parent overlap or unknown lineage')
            need(r['group_sizes_reported'],'lineage counts not reported')
        else:
            need(pm is None,'unproved parent identity')
        ee=r['arms']
        need(len(ee)>=2 and len({a.get('id') for a in ee})==len(ee) and
             all(keys(a,['id','execution','consumption']) and a['consumption'] for a in ee),'arm receipt missing')
        host_actual=any(a['execution']=='native_frozen_host' for a in ee)
        need(host_actual==r['host_observed']==(r['evidence_class']=='historical_native_host'),'host called vs model-free provenance')
        if r['budget']['comparison_kind']=='equal_declared_cost':
            need(all(a['consumption']==ee[0]['consumption'] for a in ee),'same claimed cost, different measured input allowances')
        if r['study']=='powder':
            byfold=r['result'].get('each_fold_fits_other_date')
            if r['id']=='powder_routing':
                dates=r['result']['by_date']
                need(set(byfold)==set(dates) and sum(len(x) for x in byfold.values())==len(pm) and
                     len({p for f in byfold.values() for p in f})==len(pm),'POWDER held/fit fold receipts')
    need(len({r['id'] for r in board})==len(board),'duplicate row identity')

def adjudicate(action, ids, board):
    need(action in ACTIONS and ids,'unknown request')
    b={r['id']:r for r in board}
    need(len(ids)==len(set(ids)) and set(ids)<=set(b),'unknown/duplicate comparison ID')
    rows=[b[x] for x in ids]
    r=rows[0]
    def ok(s): return {'claim':action,'rows':ids,'decision':'WITHIN_SCOPE','reason':s}
    def stop(s): return {'claim':action,'rows':ids,'decision':'NOT_ESTABLISHED','reason':s}
    if action=='describe_published':
        return ok('read verified published within-panel result with its own denominator and oracle')
    if action=='pool_score':
        return stop('no common endpoint/units/independence contract; no cross-archive score is defined')
    if action=='common_three_way_blind':
        return stop('no classical receiver/direct typed reader/frozen host triplet has matching raw input, sealed cache, read budget and independent truth receipts')
    if action=='physical_generalization':
        return stop('none of these scoped held excerpts/campaigns identifies new device/day, broad causal physics or receiver-independent deployment performance')
    if action=='readout_causality':
        return stop('no source-linked, fixed-status coordinate-changing native host run: Stage 10 has historical host outputs and separate synthetic codec readiness')
    if action=='independent_replication':
        if len(rows)<2: return stop('needs separate held groups and campaign/endpoint receipts')
        if any(q['held_parents'] is None for q in rows):
            return stop('physical parent identity not established')
        all_parents=[p for q in rows for p in q['held_parents']]
        if len(all_parents)!=len(set(all_parents)):
            return stop('same recording parents under multiple scores or policies')
        if len({q['endpoint'] for q in rows})!=1:
            return stop('distinct parents are not replication of distinct questions/endpoints')
        if len({q['study'] for q in rows})!=len(rows):
            return stop('different parent keys alone do not prove independent campaign replicate')
        return stop('independent replication requires a registered same-estimand multi-campaign contract')
    if len(rows)!=1: return stop('consume only within one explicitly typed comparison')
    if action=='independent_physical_truth':
        if r['oracle']['kind']=='published_external_geometry':
            return ok('publisher-declared fixture geometry scores this range endpoint only, not the cause or identity of a reflection')
        return stop('archive target, packet rule, model-free construction, or signal statistic is not an external physical adjudicator for this endpoint')
    if action=='shared_score_context':
        if r['budget']['comparison_kind'] in {'equal_declared_cost','offered_context_read_ablation'}:
            return ok('shared pre-query background and scored target; actual furnished evidence or reads may differ')
        return stop('native packet intervention or synthetic-only codec is not a scored archive read-policy contrast')
    if action=='same_offered_interface':
        if r['budget']['comparison_kind']=='equal_declared_cost':
            return ok('matching declared offered archive input types and resource allowance within this comparison, not a live broker audit')
        return stop('only shared context with an ablated read, historical arm carrier or synthetic codec; equal offered read rights are not demonstrated')
    if action=='matched_consumption':
        if r['budget']['comparison_kind']=='equal_declared_cost':
            return ok('matching declared input/read amount within this endpoint; not equal memory traffic, model parameters or energy')
        return stop('extra read, unmatched native access, or synthetic-only setup prevents equal consumed information claim')
    raise Closed('unknown claim')

def selftest(board):
    names={r['id']:i for i,r in enumerate(board)}
    def change(name):
        b=deepcopy(board)
        return b,b[names[name]]
    failures={}
    for label,rowname,edit in [
        ('missing pre-query budget','powder_routing',lambda r:r['budget'].pop('prequery')),
        ('denominator erases excluded frames','dichasus_position_reference',lambda r:r['coverage'][1].update(eligible=29)),
        ('unreported exclusions','dichasus_position_reference',lambda r:r['coverage'][1].update(exclusion='')),
        ('fake physical oracle','stage10_native_shape',lambda r:r['oracle'].update(kind='published_external_geometry')),
        ('invented host run','stage10_native_shape',lambda r:r.update(host_observed=True)),
        ('same held parent placed in fit','dichasus_matched_vs_shuffled',lambda r:r['fit_parents'].append(r['held_parents'][0])),
        ('inherit unknown parent identity from wire','stage10_gate1',lambda r:r.update(held_parents=['issue:guessed'])),
        ('disguise extra read under same cost','powder_routing',lambda r:r['arms'][0]['consumption'].update(later_scalar_reads=0)),
        ('declare fold same held source reused','powder_routing',lambda r:r['result']['each_fold_fits_other_date']['2022-11-23'].append(
          r['result']['each_fold_fits_other_date']['2022-04-25'][0])),
    ]:
        b,r=change(rowname); edit(r)
        try: validate(b)
        except Closed as e: failures[label]=str(e)
        else: raise AssertionError(f'fail-open: {label}')
    claims=[
      ('pool_score',['powder_routing','mcpd_external_range'],'NOT_ESTABLISHED'),
      ('independent_replication',['mcpd_phase','mcpd_external_range'],'NOT_ESTABLISHED'),
      ('independent_replication',['stage10_gate1','stage10_native_shape'],'NOT_ESTABLISHED'),
      ('readout_causality',['stage10_gate1'],'NOT_ESTABLISHED'),
      ('readout_causality',['stage10_native_shape'],'NOT_ESTABLISHED'),
      ('independent_physical_truth',['mcpd_phase'],'NOT_ESTABLISHED'),
      ('independent_physical_truth',['mcpd_prediction'],'NOT_ESTABLISHED'),
      ('independent_physical_truth',['mcpd_external_range'],'WITHIN_SCOPE'),
      ('matched_consumption',['dichasus_position_reference'],'NOT_ESTABLISHED'),
      ('same_offered_interface',['dichasus_position_reference'],'NOT_ESTABLISHED'),
      ('shared_score_context',['dichasus_position_reference'],'WITHIN_SCOPE'),
      ('same_offered_interface',['dichasus_matched_vs_shuffled'],'WITHIN_SCOPE'),
      ('matched_consumption',['dichasus_matched_vs_shuffled'],'WITHIN_SCOPE'),
      ('matched_consumption',['powder_routing'],'WITHIN_SCOPE'),
      ('matched_consumption',['powder_cache_reference'],'NOT_ESTABLISHED'),
      ('common_three_way_blind',['stage10_gate1','stage10_native_shape'],'NOT_ESTABLISHED')]
    ck=[]
    for a,n,expected in claims:
        out=adjudicate(a,n,board)
        need(out['decision']==expected,'incorrect claim gate')
        ck.append(out)
    return {'negative_manifest_mutations_checked':len(failures),'failure_messages':failures,
            'claim_decisions_checked':len(ck),'adjudication_examples':ck}

def main():
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--selftest',action='store_true')
    cli.add_argument('--claim',choices=sorted(ACTIONS))
    cli.add_argument('--verify-report',type=Path,help='fail if a local normalized report differs from its pinned inputs')
    cli.add_argument('rows',nargs='*')
    a=cli.parse_args()
    d,p=read_sources()
    board=make(d,p)
    validate(board)
    obj={'schema':'emff_q20_existing_aggregate_envelopes_v1','source_pins':p,'comparisons':board,
         'common_three_way_blind_results':0,'global_rank_or_score':None}
    if a.verify_report:
        candidate=json.loads(a.verify_report.read_bytes())
        need(keys(candidate,['comparisons','source_pins']),'no auditable manifest')
        validate(candidate['comparisons'])
        need(candidate==obj,'report disagrees with locked upstream receipts')
    if a.selftest: obj=selftest(board)
    if a.claim: obj=adjudicate(a.claim,a.rows,board)
    print(jsonfmt(obj),end='')

if __name__=='__main__':
    main()
