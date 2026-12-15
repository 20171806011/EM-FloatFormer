"""Cold proof of the allocated V42 stage0 dispatch bug and one-line fix.
Reads verified source + scalar logs only. Never imports actual trainer or data.
"""
from __future__ import annotations
import argparse,ast,hashlib,json,sys,time
from difflib import unified_diff
from pathlib import Path
from types import SimpleNamespace

OLD = "cursor=((r['root_sha'],lambda a,b,c,r=r:builder(r,a,b,c)) for r in rows[:G.ACCUM])"
NEW = "cursor=((r['root_sha'],lambda a,b,r=r:builder(r,a,b,t)) for r in rows[:G.ACCUM])"
PRODUCER='5fc65ed863bad41b8a7bbacc1e8c005ad81907760321067045557a5ed8e080c4'
CONTRACT='5ed05aceb94e22775ed84ad5e427894787d70dde51b7281ea55e932e99de00b7'
SCIENCE='b50c263a758e7309ba47a468e7f89fab38c96bc6a5dc01159efe686a755e4106'

def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def root(s):return hashlib.sha256(s.encode()).hexdigest()
def one(module,name):
    names=[n for n in module.body if isinstance(n,ast.FunctionDef) and n.name==name]
    assert len(names)==1,name
    return names[0]
def assignment(f,name):
    hits=[n for n in ast.walk(f) if isinstance(n,ast.Assign) and len(n.targets)==1
          and isinstance(n.targets[0],ast.Name) and n.targets[0].id==name]
    assert len(hits)==1,name
    return hits[0]
def relevant_statement(f,code):
    hits=[n for n in ast.walk(f) if isinstance(n,ast.Assign) and ast.unparse(n)==code]
    assert len(hits)==1,code
    return hits[0]
def execute(node,ns):
    exec(compile(ast.Module(body=[node],type_ignores=[]),'<verified isolated AST>','exec'),ns)

class Tick:
    def item(self):return 2
class Dense:
    def detach(self):return self
    def view(self,shape):assert shape==-1;return self
    def numel(self):return 1
    def __getitem__(self,idx):assert isinstance(idx,slice);return self
class Parameter:
    grad=None
class Loss:
    def __init__(self,leaves):self.leaves=leaves
    def __truediv__(self,b):assert b==16;return self
    def backward(self):
        for p in self.leaves:p.grad=Dense()
    def detach(self):return self
    def __float__(self):return .125

def main(folder,out,contract_path=None,working=None,working_contract=None):
    assert sha(folder/'gpu_train42.py')==PRODUCER
    contract_path=folder/'gpu_contract42.py' if contract_path is None else contract_path
    assert sha(contract_path)==CONTRACT
    assert sha(folder/'science.lock.json')==SCIENCE
    source=(folder/'gpu_train42.py').read_text()
    contract=contract_path.read_text()
    manifest=json.loads((folder/'science.lock.json').read_text())
    assert manifest['sources']['gpu_train42.py']==PRODUCER and manifest['sources']['gpu_contract42.py']==CONTRACT
    log=[json.loads(l) for l in (folder/'gpu-first-run.jsonl').read_text().splitlines()]
    assert log[0]['science_sha']==SCIENCE and log[-1]['event']=='micro_start' and log[-1]['microbatch']==1
    assert not any(l['event'] in ('micro_backward_complete','actual_adamw_update_applied_private','committed_numeric_preflight_receipt') for l in log)
    assert source.count(OLD)==1 and NEW not in source
    candidate=source.replace(OLD,NEW,1);candidate_sha=root(candidate)
    orig_ast=ast.parse(source);exact_ast=ast.parse(candidate);contract_ast=ast.parse(contract)
    fixed_ast=exact_ast if working is None else ast.parse(working.read_text())
    ori_run=one(orig_ast,'run');new_run=one(fixed_ast,'run')
    equal=lambda x,y:ast.dump(x,include_attributes=False)==ast.dump(y,include_attributes=False)
    for k in ('builder','cursor'):
        assert equal(assignment(new_run,k),assignment(one(exact_ast,'run'),k))
    old_tr=one(orig_ast,'train_remaining');new_tr=one(fixed_ast,'train_remaining')
    assert ast.dump(old_tr,include_attributes=False)==ast.dump(new_tr,include_attributes=False)
    boot=one(contract_ast,'preflight_once')
    if working_contract is not None:
        assert equal(boot,one(ast.parse(working_contract.read_text()),'preflight_once'))
    act=relevant_statement(boot,'x, p, y = build(host, connector)')
    assert ast.unparse(relevant_statement(old_tr,'x, p, y = build(r, host, conn, t)'))=='x, p, y = build(r, host, conn, t)'

    host,connector,tok,ticket=object(),object(),object(),object()
    dtype=object();leaves=[Parameter(),Parameter()]
    model_calls=[];later_events=[];guard_calls=[]
    t=SimpleNamespace(float32=dtype,cuda=SimpleNamespace(synchronize=lambda index:guard_calls.append(('sync',index))),
                      isfinite=lambda _:SimpleNamespace(all=lambda:True))
    def make_row(r,a,b,c,d):
        assert a is host and b is connector and c is tok and d is t,'stage changed native object'
        model_calls.append(r['i'])
        return ('embedding',r['i'],'tokens')
    def matched_loss(tt,h,x,p,y):
        assert tt is t and h is host and x=='embedding' and type(p) is int and y=='tokens'
        return Loss(leaves)
    G=SimpleNamespace(ACCUM=16,TRAIN_STEPS=2,guard=lambda tk:guard_calls.append(('guard',tk)),
                      pgroup=lambda tt,a,b:([('qwen.mock',leaves[0])],[('connector.mock',leaves[1])]),
                      lr_for=lambda step:(1e-5,1e-4),label_logits_loss=matched_loss,
                      audit_gradients=lambda tt,named:{'actual_mock_named_leaves':len(named)},
                      memory_report=lambda tt:{'mock':True})
    ns=dict(dataset=SimpleNamespace(build_train_row=make_row),tok=tok,t=t,host=host,connector=connector,
            rows=[dict(i=i,root_sha=root(str(i))) for i in range(32)],G=G)
    for nm in ('builder','cursor'):execute(assignment(ori_run,nm),ns)
    fp,ns['build']=next(ns['cursor'])
    assert fp==ns['rows'][0]['root_sha']
    try:execute(act,ns)
    except TypeError as e:assert 'missing 1 required positional argument' in str(e) and "'c'" in str(e);failure=str(e)
    else:raise AssertionError('frozen dispatch unexpectedly passed')
    assert not model_calls,'dataset callback should not run before TypeError'
    for nm in ('builder','cursor'):execute(assignment(new_run,nm),ns)
    for j,(fp,ns['build']) in enumerate(ns['cursor']):
        execute(act,ns)
        assert fp==ns['rows'][j]['root_sha'] and (ns['x'],ns['p'],ns['y'])==('embedding',j,'tokens')
    assert model_calls==list(range(16)),'patched stage0 dropped or repeated a row'
    class Optim:
        param_groups=[{},{}]
        state={p:dict(step=Tick(),exp_avg=SimpleNamespace(dtype=dtype),exp_avg_sq=SimpleNamespace(dtype=dtype)) for p in leaves}
        n=0
        def zero_grad(self,set_to_none):
            assert set_to_none is True
            for p in leaves:p.grad=None
        def step(self):
            assert all(p.grad is not None for p in leaves)
            self.n+=1
    opt=Optim()
    ns.update(checked=lambda b,m:None if b else (_ for _ in ()).throw(AssertionError(m)),time=time)
    execute(new_tr,ns)
    r=ns['train_remaining'](t,ticket,host,connector,opt,ns['rows'],ns['builder'],
                 lambda kind,value:later_events.append((kind,value)),lambda **x:guard_calls.append(('train',x)))
    assert model_calls==list(range(32)) and opt.n==1
    assert r['optimizer_steps']==2 and later_events[0][0]=='locked_update_start' and later_events[-1][0]=='completed_fixed_update'
    assert not any(x in sys.modules for x in ('torch','transformers','dataset42','gpu_train42','gpu_contract42'))
    patch=''.join(unified_diff(source.splitlines(keepends=True),candidate.splitlines(keepends=True),
                               fromfile='a/gpu_train42.py',tofile='b/gpu_train42.py'))
    print(json.dumps(dict(science_sha=SCIENCE,producer_sha=PRODUCER,contract_sha=CONTRACT,candidate_producer_sha=candidate_sha,
              frozen_error=failure,real_first_log_last='micro_start',invocations_after_frozen_error=0,
              candidate_cold_preflight_rows=16,unchanged_cold_train_remaining_rows=16,working_producer_sha=None if working is None else sha(working),
              working_contract_sha=None if working_contract is None else sha(working_contract),
              code_started_torch=False,model_or_data_read=False,source_modified=False,patch=patch),sort_keys=True,indent=2))
    if out is not None:
        with out.open('x') as f:f.write(patch)

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--source',type=Path,required=True)
    p.add_argument('--patch-out',type=Path)
    p.add_argument('--contract',type=Path);p.add_argument('--working',type=Path);p.add_argument('--working-contract',type=Path)
    a=p.parse_args();main(a.source,a.patch_out,a.contract,a.working,a.working_contract)
