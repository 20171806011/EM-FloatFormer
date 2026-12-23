import copy,json
from collections import Counter
from pathlib import Path
P=json.loads(Path(__file__).with_name('PLAN.json').read_text())
APPROVED={31:71}
NATIVE_DENIED={'target','label','signed_target','native_label','native_truth','score_answer'}
class Refusal(Exception): pass
def require(ok,code):
    if not ok:raise Refusal(code)
def pair_map(pairs):
    d={}
    for k,v in pairs:
        require(k not in d,'DUP_JSON_KEY')
        d[k]=v
    return d
def parse(raw):
    return json.loads(raw,object_pairs_hook=pair_map)
def schema(d,keys,code='SCHEMA'):
    require(type(d) is dict,code)
    require(not(d.keys()&NATIVE_DENIED),'LABEL_IN_NATIVE_INPUT')
    require(set(d)==set(keys.split()),code)
def ints(*v):
    require(all(type(n) is int and 0<=n<2**31 for n in v),'SCHEMA')
def check(doc):
    try:
        schema(doc,'version roots truth_route')
        require(type(doc['version']) is int and doc['version']==1 and type(doc['roots']) is list,'SCHEMA')
        require(doc['truth_route']=='scorer','TRUTH_RECIPIENT')
        roots=set();blocks=set();events=set();parents={};roles=set();refhandles=set();archives=set()
        native=[];private=[]
        for row in doc['roots']:
            schema(row,'rid block parent event role context preset evidence cut archive refs')
            rid,blk,parent,ev,ctx,pre,evid,cut=(row[k] for k in 'rid block parent event context preset evidence cut'.split())
            ints(rid,blk,parent,ev,ctx,pre,evid,cut)
            role=row['role']
            require(role in ('qual','held'),'SCHEMA')
            roles.add(role)
            require(rid not in roots,'DUP_ROOT')
            require(blk not in blocks,'DUP_BLOCK')
            require(ev not in events,'DUP_EVENT')
            if parent in parents:
                require(parents[parent]==role,'PARENT_SPLIT_OVERLAP')
                raise Refusal('PARENT_REUSE')
            roots.add(rid);blocks.add(blk);events.add(ev);parents[parent]=role
            require(ctx in APPROVED,'CONTEXT_MISMATCH')
            require(APPROVED[ctx]==pre,'PRESET_MISMATCH')
            require(evid<=cut,'POST_CUT_EVIDENCE')
            ar=row['archive']
            schema(ar,'handle event context preset cut')
            ints(*(ar[k] for k in 'handle event context preset cut'.split()))
            require(tuple(ar[k] for k in 'event context preset cut'.split())==(ev,ctx,pre,cut),'ARCHIVE_LINEAGE_MISMATCH')
            require(ar['handle'] not in archives,'ARCHIVE_REUSE')
            archives.add(ar['handle'])
            rs=row['refs']
            require(type(rs) is list and len(rs)==2,'PAIR_SCHEMA')
            validated=[]
            for z in rs:
                require(type(z) is dict and 'truth' in z,'MISSING_TRUTH')
                schema(z,'handle event context preset enrolled ask truth')
                ints(*(z[k] for k in 'handle event context preset enrolled ask'.split()))
                require(z['event']==ev,'REF_EVENT_MISMATCH')
                require(z['context']==ctx,'CONTEXT_MISMATCH')
                require(z['preset']==pre,'PRESET_MISMATCH')
                require(z['enrolled']<=cut,'POST_CUT_ENROLLMENT')
                require(z['ask']>cut,'REQUEST_BEFORE_CUT')
                require(type(z['truth']) is int and z['truth'] in (-1,1),'MISSING_TRUTH')
                require(z['handle'] not in refhandles,'REF_REUSE')
                refhandles.add(z['handle'])
                validated.append(z)
            require(validated[0]['truth']!=validated[1]['truth'],'NO_SIGN_CHANGE')
            if role=='held':
                for z in validated:
                    native.append(dict(query_handle=z['handle'],archive_handle=ar['handle'],ref_handle=z['handle']))
                    private.append(dict(query_handle=z['handle'],truth=z['truth']))
        require(roles=={'qual','held'},'SPLIT_INCOMPLETE')
        return dict(code='STRUCTURE_ONLY_PASS',native=native,private_scorer=private)
    except Refusal as e:
        return dict(code=str(e),native=[],private_scorer=[])
def fixture():
    rows=[]
    for i in range(3):
        role='qual' if i==0 else 'held'
        ev=100+i
        rows.append(dict(rid=1013+i,block=520+i,parent=641+i,event=ev,role=role,context=31,preset=71,evidence=2,cut=4,
                 archive=dict(handle=983+i,event=ev,context=31,preset=71,cut=4),
                 refs=[dict(handle=200+10*i+j,event=ev,context=31,preset=71,enrolled=1,ask=5,truth=t)
                       for j,t in enumerate((-1,1) if i%2==0 else (1,-1))]))
    return dict(version=1,truth_route='scorer',roots=rows)
def checks():
    out={};report=None
    base=fixture()
    for name,expected in P['expected'].items():
        d=copy.deepcopy(base);q,h,g=d['roots']
        if name=='mirrored_labels':h['refs'][1]['truth']=h['refs'][0]['truth']
        if name=='repeated_root':g['rid']=h['rid']
        if name=='reused_block':g['block']=h['block']
        if name=='repeated_child_same_parent':g['parent']=h['parent']
        if name=='qualification_parent_leak':g['parent']=q['parent']
        if name=='wrong_root_equal_marginal':
            h['refs'],g['refs']=g['refs'],h['refs']
            refbag=lambda x:Counter(json.dumps(z,sort_keys=True) for y in x['roots'] for z in y['refs'])
            assert refbag(d)==refbag(base)
        if name=='wrong_context':h['refs'][1]['context']=772
        if name=='wrong_preset':h['refs'][1]['preset']=773
        if name=='missing_truth':del g['refs'][1]['truth']
        if name=='mismatched_archive':h['archive']['event']=g['event']
        if name=='after_cut_evidence':h['evidence']=5
        if name=='after_cut_enrollment':h['refs'][0]['enrolled']=5
        if name=='early_request':h['refs'][0]['ask']=4
        if name=='native_label_field':h['archive']['native_truth']=1
        if name=='truth_redirect':d['truth_route']='native'
        if name=='duplicate_json_key':
            try:parse('{"version":1,"version":2}')
            except Refusal as e:out[name]=str(e)
            assert out[name]==expected
            continue
        res=check(d)
        out[name]=res['code']
        assert res['code']==expected
        if expected=='STRUCTURE_ONLY_PASS':
            assert len(res['native'])==len(res['private_scorer'])==4
            assert all(set(row)=={'query_handle','archive_handle','ref_handle'} for row in res['native'])
            assert [z['query_handle'] for z in res['native']]==[z['query_handle'] for z in res['private_scorer']]
            report=res['native']
        else:assert not res['native'] and not res['private_scorer']
    return dict(results=out,sanitized_native_ticket_preview=report,
        wrong_root_full_reference_multiset_unchanged=True,actual_authenticated_acquisitions=0)
if __name__=='__main__':print(json.dumps(checks(),indent=2))
