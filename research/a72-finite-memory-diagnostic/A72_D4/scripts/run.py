"""连续执行、计 CPU，支持在复制件内重新验证。新盲检仅允许原始封存流程。
用法 python3 -IB scripts/run.py study|replay [--theory /path/to/EMFA_exact.py]。
"""
from pathlib import Path
from datetime import datetime, timezone
import sys, time, hashlib,resource, json,subprocess,platform, argparse, tempfile
if not __debug__: raise SystemExit('禁止关闭断言')
root=Path(__file__).resolve().parents[1]
sha=lambda f:hashlib.sha256(f.read_bytes()).hexdigest()
stamp=lambda:datetime.now(timezone.utc).isoformat()
def cpu():
    r=resource.getrusage(resource.RUSAGE_CHILDREN)
    return r.ru_utime+r.ru_stime+time.process_time()
def dump(f,w):
    f.write_text(json.dumps(w,indent=2,ensure_ascii=False)+'\n')
def get(f):
    return json.loads(f.read_bytes())
ap=argparse.ArgumentParser()
ap.add_argument("kind",choices=['study','replay'])
ap.add_argument("--theory",type=Path)
opt=ap.parse_args()
study=opt.kind=='study'
record=root/'records'
review=root/'review'
proto=root/'protocol.json'
params=get(proto)
fp=get(record/'freeze.json')
assert sha(proto)==fp['protocol']
lockfiles=['scripts/main.py','scripts/score.py','scripts/blind.py','scripts/run.py','scripts/seal.py','protocol.json']
lock={n:sha(root/n) for n in lockfiles}
if study:
    with (record/'locked.json').open('x') as f:json.dump(dict(utc=stamp(),sha256=lock),f,indent=2)
else:
    assert lock==get(record/'locked.json')['sha256']
old={}
if not study:
    for folder in ('inputs','results','review'):
        old.update({p:sha(p) for p in (root/folder).glob('*.json') if p.name!='theory_a.json' or opt.theory})
history={'mode':opt.kind,'utc':stamp(),'python':sys.version.split()[0],'architecture':platform.machine(),'runs':[]}
def run(tag,script,args=(),stdin=b'',silent=False,cwd=root):
    remain=800-int(cpu())
    if remain<2:raise SystemExit('CPU limit: preserve completed certificates')
    def cap():resource.setrlimit(resource.RLIMIT_CPU,(min(remain,90),min(remain,90)))
    t0=cpu();wall=time.monotonic()
    proc=subprocess.run([sys.executable,'-IB',str(script)]+list(args),input=stdin,stdout=subprocess.PIPE,
                        stderr=subprocess.PIPE,cwd=cwd,preexec_fn=cap,timeout=120)
    history['runs'].append(dict(tag=tag,exit=proc.returncode,cpu_s=cpu()-t0,wall_s=time.monotonic()-wall,utc=stamp()))
    if study:dump(record/'cpu_study.json',history)
    if proc.returncode:
        sys.stderr.write(proc.stderr.decode());raise RuntimeError('failed: '+tag)
    if not silent:print(proc.stdout.decode().strip(),flush=True)
    return proc.stdout
def run_sealed(names,mode):
    checks={}
    for name in names:
        path=root/('holdout' if mode=='blind' else 'inputs')/(name+'.json')
        if mode=='blind':assert sha(path)==fp['challenge_sha256'][name]
        channel=get(path)
        data=json.dumps(dict(protocol=params,channel={'P_x_given_theta':channel['P_x_given_theta']})).encode()
        # This temporary directory is empty. The standalone audit script uses only stdin and stdout.
        with tempfile.TemporaryDirectory() as loc:
            out=run('independent-'+name,root/'scripts/blind.py',stdin=data,silent=True,cwd=loc)
        output=review/(name+'.json')
        output.write_bytes(out)
        checks[name]=sha(output)
    return checks
run('primary',root/'scripts/main.py',['primary'])
run_sealed(['main','H_only'],'public')
submitted=run_sealed(sorted(fp['challenge_sha256']),'blind')
if study:
    with (record/'blind_receipt.json').open('x') as f:
        json.dump(dict(utc=stamp(),locked_sha256=sha(record/'locked.json'),result_sha256=submitted),f,indent=2)
else:
    assert submitted==get(record/'blind_receipt.json')['result_sha256']
print('blind output sealed',submitted,flush=True)
run('reveal',root/'scripts/main.py',['blind'])
for name in ('main','H_only','B1','B2'):
    a=get(root/'results'/(name+'.json'))
    b=get(review/(name+'.json'))
    assert len(a['checks'])==len(b['checks'])
    for t,s in zip(a['checks'],b['checks']):
        for key in ('D','rule','N','K','alpha','coarse'):
            assert t[key]==s[key],(name,key,t[key],s[key])
        assert {z['word_mask'] for z in t['family']}=={z['mask'] for z in s['family']}
        assert all(t.get('grid_checks',{}).values())
    print(name,'independent family, K, alpha, uniform bound, grid certificates OK',flush=True)
if opt.theory:
    script=opt.theory.resolve()
    assert sha(script)==params['theory_a']['solver_sha256']
    cross={}
    for name in ['main','H_only','B1','B2','class_only','one_bit','cheaper_refusal','near_boundary','snapped']:
        a=get(root/'results'/(name+'.json'))
        for t in a['checks']:
            if t['rule']!='single':continue
            table={'D':t['D'],'c':[r['c'] for r in a['rows']]}
            key=name+'_'+t['D'].replace('/','-')
            s=json.loads(run('theory-'+key,script,['--stdin'],json.dumps(table).encode(),True))
            assert s['K']==t['K'] and str(s['T'])==str(t['K'])
            assert {sum(1<<i for i in s0['X']) for s0 in s['maximal_sets']}=={int(z['word_mask'],16) for z in t['family']}
            cross[key]=s
    dump(review/'theory_a.json',cross)
    print('archived single-position solver agreements',len(cross))
if old:
    for p,h in old.items():
        assert p.is_file() and sha(p)==h,p.relative_to(root)
    print('byte-identical deterministic outputs',len(old))
history.update(stop_utc=stamp(),cpu_s=cpu())
if study:dump(record/'cpu_study.json',history)
print('total process plus children CPU',history['cpu_s'])
