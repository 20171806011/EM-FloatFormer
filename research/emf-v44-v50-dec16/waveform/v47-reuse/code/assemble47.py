"""V47 deterministic extraction from V46. No model generation, no new raw waveforms.
This code is the private data steward; host only loads explicitly enumerated input artifacts.
"""
import argparse,itertools,json,sys,hashlib
from pathlib import Path
from collections import Counter,defaultdict
import numpy as np
def req(q,s='V47 contract'):
    if not q:raise ValueError(s)
def h(a):return hashlib.sha256(a.tobytes()).hexdigest()
def js(x):return json.dumps(x,sort_keys=True,allow_nan=False,separators=(',',':'))
def hx(x):return hashlib.sha256(js(x).encode()).hexdigest()
def fsha(p):
    with p.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
def get(p):return [json.loads(v) for v in p.read_text().splitlines()]
def put(p,y):
    with p.open('x') as z:
        for u in y:z.write(js(u)+'\n')
def npz(p,**arrays):
    with p.open('xb') as f:np.savez(f,**arrays)
SCIENCE={'schema':'V47-O/TABLE-v1','source':'V46 content, already recorded',
         'root1_ordinal':0,'root2_ordinal':1,'common_priority':'(7+19*j)%192, first ten excluding both edited positions',
         'forced_slots':[0,1],'blind_swaps':[[0,1],[1,0]],'atlas':[14,40],
         'blind_table':{'P':'R14','Q':'R40','U':'R40','V':'R14'},
         'tokens':[' red',' blue',' green',' gold'],'token_ids':[2518,6303,6176,6623]}
def one(source,m):
    sys.path.insert(0,str(source/'code'))
    import generate46 as g, dataset42 as d
    sys.path.insert(0,str(d.V39/'world'))
    import world39 as w
    seed=(source/'evaluator/seed.txt').read_text().strip()
    root=d.objsha([g.NS,seed,'opaque content root',m])[:24]
    rng=g.make_rng(w,seed,'content',m)
    word=g.tri(w,rng('three messages and two spots'))
    edited=np.flatnonzero((word!=word[0:1]).any(axis=0)).tolist()
    req(len(edited)==2 and all(len(set(word[:,a]))==3 for a in edited),'unexpected edit positions')
    roster=[(7+19*j)%word.shape[1] for j in range(word.shape[1])]
    req(len(set(roster))==word.shape[1]==192)
    common=[p for p in roster if p not in edited][:10]
    selection=sorted(common+edited)
    glyph=word[:,selection].astype('u1')
    req(len(common)==10 and all(np.count_nonzero(glyph[a]!=glyph[b])==2 for a,b in itertools.combinations(range(3),2)))
    book={v:w._code(a) for v,a in enumerate(word)}
    return root,glyph,book,dict(root=root,positions=selection,edited=edited,common=sorted(common),
                                mark='generator-only, never provide to host')
def nochange(source,idx,truth):
    with np.load(source/'raw.npz',allow_pickle=False) as z:
        id=z['uid']; x=z['main'];r=z['ref']
    for i,t in zip(idx,truth,strict=True):
        req(id[i]==t['uid'] and h(x[i])==t['main_sha'] and h(r[i])==t['ref_sha'],
            'previous physically sealed bytes mismatch')
    return x,r
def prep_oracle(source,dest,m,truth):
    root,letters,code,receipt=one(source,m)
    private=[];p=[];q=[]
    source_index=[i for i,z in enumerate(truth) if z['root']==root]
    inside=[truth[i] for i in source_index]
    req(len(inside)==18 and Counter(z['answer'] for z in inside)==dict.fromkeys(('P','Q','ABSENT'),6))
    req({(tuple(z['history']),z['ref_symbol']) for z in inside}==
        {(pair,j) for pair in itertools.permutations(range(3),2) for j in range(3)})
    nochange(source,source_index,inside)
    for z in inside:
        a,b=z['history'];f=z['ref_symbol']
        req(z['code_sha']==code[f] and z['word_sha']==code[f],'clean reference lineage changed')
        p.append(letters[[a,b]])
        q.append(letters[[f]])
        private.append(dict(uid=z['uid'],root=root,history=[a,b],ref_symbol=f,answer=z['answer'],
                   source_main_sha=z['main_sha'],source_ref_sha=z['ref_sha']))
    H=np.stack(p);R=np.stack(q)
    req(H.shape==(18,2,12) and H.dtype=='u1' and R.shape==(18,1,12) and R.dtype=='u1')
    sets=[defaultdict(Counter) for _ in range(4)]
    for i,z in enumerate(private):
        r=R[i].tobytes();y=z['answer']
        for a,part in zip(sets,(H[i].tobytes(),r,(H[i,0].tobytes(),r),(H[i,1].tobytes(),r)),strict=True):
            a[part][y]+=1
    bounds=[sum(max(e.values()) for e in fam.values()) for fam in sets]
    req(bounds==[6,6,12,12],'oracle induced observation ceiling drift')
    receipt['one_side_exact_ceilings']=bounds
    name=f'root{m+1}'
    npz(dest/('discrete_'+name+'.npz'),uid=np.array([z['uid'] for z in private],'<U32'),main_symbols=H,ref_symbols=R)
    put(dest/'evaluator'/('oracle_'+name+'.jsonl'),private)
    put(dest/'evaluator'/('oracle_positions_'+name+'.json'),[receipt])
    return root
def label_for(addr,atlas,kind):
    if addr is None:return 'NONE'
    u=[k for k in ('U','V') if atlas[k]==addr]
    req(len(u)==1)
    return u[0] if kind=='short' else addr
def prep_addr(source,out,truth,root):
    i=[k for k,z in enumerate(truth) if z['root']==root and z['history'] in SCIENCE['blind_swaps']]
    r=[truth[k] for k in i]
    req(len(i)==6 and Counter(z['answer'] for z in r)==dict.fromkeys(('P','Q','ABSENT'),2))
    X,Y=nochange(source,i,r)
    with np.load(source/'inputs.npz',allow_pickle=False) as z:
        names=('uid','main_x','main_w','ref_x','ref_w');req(set(z.files)==set(names))
        arrays={n:z[n] for n in names}
    req(len({z['main_sha'] for z in r})==2 and len({z['ref_sha'] for z in r})==3)
    rc={}
    for a,b in itertools.product(SCIENCE['blind_swaps'],range(3)):
        v=[k for k in i if truth[k]['history']==a and truth[k]['ref_symbol']==b]
        req(len(v)==1);rc[tuple(a),b]=v[0]
    seeds=rc[(0,1),0]
    a0,b0=truth[seeds]['at']
    atlas=[(a0+384)//128,(b0+384)//128]
    req(atlas==SCIENCE['atlas'])
    req(all(z['at']==[a0,b0] for z in r))
    req(all(Y[rc[(0,1),k]].tobytes()==Y[rc[(1,0),k]].tobytes() for k in range(3)))
    # Each source index stays private. Chronological assignment follows P/Q
    # table, not its file row. Both response columns are always shown.
    maps=[];sheet=[];transfer=[]
    p0,q0=[f'R{x:02d}' for x in atlas]
    for a,b in itertools.product((0,1),repeat=2):
        u=hx(['EMF/V47',str(truth[seeds]['uid']),a,b])[:32]
        slot='PQ'[::(-1 if a else 1)]
        response='UV'[::(-1 if b else 1)]
        table={slot[0]:p0,slot[1]:q0,response[0]:p0,response[1]:q0}
        coarse=dict(uid=u,slot_order=list(slot),**table)
        maps.append(coarse)
        transfer.append(dict(uid=u,source_uid=truth[seeds]['uid'],stream='forced H only'))
        for z in ('P','Q'):
            addr=table[z]
            sheet.append(dict(uid=u,forced=z,expected_short=label_for(addr,table,'short'),
                              expected_address=label_for(addr,table,'address')))
    # Random-looking order independent from answers; H arrays exactly reused.
    maps.sort(key=lambda z:hx(['case order',z['uid']]))
    f=np.array([z['uid'] for z in maps],'<U32')
    npz(out/'address_forced.npz',uid=f,main_x=np.repeat(arrays['main_x'][seeds:seeds+1],4,axis=0),
                       main_w=np.repeat(arrays['main_w'][seeds:seeds+1],4,axis=0))
    put(out/'forced_maps.jsonl',maps)
    put(out/'evaluator/forced_truth.jsonl',sheet)
    bt=SCIENCE['blind_table'];maps=[];sheet=[]
    for k in i:
        row=truth[k];u=row['uid'];z=row['answer']
        expected=bt[z] if z in ('P','Q') else None
        maps.append(dict(uid=u,slot_order=['P','Q'],**bt))
        transfer.append(dict(uid=u,source_uid=u,stream='blind H and R'))
        sheet.append(dict(uid=u,root=root,history=row['history'],ref_symbol=row['ref_symbol'],binding=z,
                          expected_short=label_for(expected,bt,'short'),expected_address=label_for(expected,bt,'address')))
        req(str(arrays['uid'][k])==u)
    npz(out/'address_blind.npz',**{n:o[i] for n,o in arrays.items()})
    put(out/'blind_maps.jsonl',maps)
    put(out/'evaluator/blind_truth.jsonl',sheet)
    put(out/'evaluator/lineage_for_audit.jsonl',transfer)
    put(out/'evaluator/physical_lineage.json',[dict(root=root,source_candidate_front=truth[seeds]['uid'],earlier_start=a0,later_start=b0,
            table_atlas=[p0,q0],synthetic_new_sample_count=0,forced_paths=8,blind_true_cases=4,blind_absent_cases=2)])
def manifest(out,names,stem):
    with (out/'locked'/stem).open('x') as p:
        for n in names:p.write(f'{fsha(out/n)}  {n}\n')
def run(source,out,gate=None):
    stated=json.loads((out/'locked/protocol.json').read_text())
    req(stated['parameters']==SCIENCE and stated['assembler']==fsha(Path(__file__)),'unfrozen extraction')
    truth=get(source/'evaluator/content.jsonl')
    if gate is not None:
        # Root-owned, independently sealed approval receipt. Never sourced
        # from the model producer. Existing root0 fixture must remain frozen.
        ack=json.loads(gate.read_text())
        req(ack.get('root1_correct')==ack.get('root1_total')==18 and ack.get('reviewed') is True
            and ack.get('root1_input_sha256')==fsha(out/'discrete_root1.npz'),
            'no valid independent 18/18 release receipt')
        prep_oracle(source,out,1,truth)
        manifest(out,['discrete_root2.npz'],'root2-input.sha256')
        manifest(out,['evaluator/oracle_root2.jsonl','evaluator/oracle_positions_root2.json'],'root2-truth.sha256')
        return
    first=prep_oracle(source,out,0,truth)
    prep_addr(source,out,truth,first)
    names=['discrete_root1.npz','address_forced.npz','address_blind.npz','forced_maps.jsonl','blind_maps.jsonl','token_map.json']
    manifest(out,names,'inputs.sha256')
    manifest(out,['evaluator/'+n for n in ('oracle_root1.jsonl','oracle_positions_root1.json','forced_truth.jsonl',
                 'blind_truth.jsonl','lineage_for_audit.jsonl','physical_lineage.json')],'truth.sha256')
    put(out/'READY.json',[dict(oracle1_rows=18,force_maps=4,blind_cases=6,root2_ready=False,
                              membership_input_only=True,same_unchanged_waveform=True)])
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--source',type=Path,required=True);p.add_argument('--out',type=Path,required=True)
    p.add_argument('--release-root2',type=Path);z=p.parse_args()
    run(z.source.resolve(),z.out.resolve(),z.release_root2)

