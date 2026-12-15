#!/usr/bin/env python3
"""Optional CPU rerun of the hash-pinned historical checkers, no models.
Use Python 3.12 or later. Supply the directory prepared by get_public.sh.
Only public files in the two named research subtrees are used.
"""
import io,tarfile,tempfile,subprocess,sys,hashlib,json,argparse
from pathlib import Path
from archive_audit import raw_archive
THEORY='83e20cbf7efd1f1ae64e90532674d671cd24decc'
MANIFEST='465426c346357c28ab94befd84ac6f50255a955f4929ef871d011e7e04a1794d'
def sha(b):return hashlib.sha256(b).hexdigest()
def check(d):
    records=(d/'SHA256SUMS').read_text().splitlines()
    for line in records:
        digest,rel=line.split(maxsplit=1)
        f=d/rel
        if not f.resolve().is_relative_to(d.resolve()) or digest!=sha(f.read_bytes()):raise ValueError('manifest mismatch')
    return len(records)
def run(d,program,*args):
    res=subprocess.run([sys.executable,'-B',program,*map(str,args)],cwd=d,capture_output=True,check=False)
    if res.returncode:raise RuntimeError(program+'\n'+res.stderr.decode()[-2400:])
    return res.stdout
def theoretical(root):
    base=Path(root)/'research/lv5-reverse-frontier-dec14'
    assert sha((base/'SHA256SUMS').read_bytes())==MANIFEST
    out={'reference':THEORY,'files_verified':check(base),'byte_equal':{}}
    cases={1:[('audit','rational')],2:[('audit','rational'),('rawaudit','raw'),('capsule','capsule'),('rateaudit','fixed')],
           4:[('oracle','oracle'),('dryrun','dryrun'),('menu_check','menu'),('ideal_power','power')]}
    for n,pairs in cases.items():
        path=next(base.glob(f'0{n}-*'))
        for program,record in pairs:
            actual=run(path,program+'.py')
            assert actual==(path/'evidence'/f'{record}.txt').read_bytes(),program
            out['byte_equal'][f'0{n} {program}']=sha(actual)
    path=base/'03-range4'
    actual=run(path,'verify.py','--cpu')
    assert b'PASS' in actual
    out['RANGE4']=actual.decode().strip()
    for f in ('evidence/grid.json','evidence/reverse.json','evidence/controls.txt','src/Witness.lean'):
        out['byte_equal']['03 '+f]=sha((path/f).read_bytes())
    return out

def historical(root,p):
    out={}
    for k in ('v38b','v38r','v39r','v39h','v40','v41'):
        data=raw_archive(root,k)
        with tarfile.open(fileobj=io.BytesIO(data),mode='r:xz') as t:
            assert all(r.isdir() or r.isreg() for r in t.getmembers())
            t.extractall(path=p,filter='data')
    paths=[p/s for s in ('v38-base','v38-repair','v39-execution','v39-host','v40-execution','v41-execution')]
    out['verified_members']={d.name:check(d)for d in paths}
    for ix,program,args,gold in (
        (0,'v38_audit','--dir held --dev-dir dev','BLIND-RESULT.json'),
        (1,'v38_repair_audit','--repair-held repair_held --repair-dev repair_dev --original-held ../v38-base/held --original-dev ../v38-base/dev','REPAIR-BLIND-RESULT.json'),
        (2,'v39_audit','--dir held --dev-dir dev','BLIND-RESULT.json')):
        d=paths[ix];r=p/(program+'.json')
        run(d,'audit/'+program+'.py',*args.split(),'--out',r)
        assert r.read_bytes()==(d/'audit'/gold).read_bytes()
        out[program]=sha(r.read_bytes())
    d=paths[2]
    paired=run(d,'audit/diagnose_pair.py','held')
    assert paired==(d/'audit/PAIRED-DIAGNOSIS.json').read_bytes()
    out['v39_paired']=sha(paired)
    d=paths[3]
    detail=run(d,'host-independent/audit_released.py','--run','run','--prior-seconds','19.410063317001914',
           '--approved-total','414','--lock','0114c21005172d8dafe733b127116ef9e87b0e3cc511ad5e29d3644d64b4827d')
    expected=(d/'host-independent/AUDIT.json').read_bytes()
    assert json.loads(detail)['scores']==json.loads(expected)['independent_scores']
    assert json.loads(detail)['agrees_with_official'] is True
    # The published detail report and the aggregation report have different
    # schemas. Match the aggregate with its producer and only the shared
    # per-condition scores to the detail checker. Keep both failures visible.
    out['different_detail_and_aggregate_bytes']=detail!=expected
    out['v39_host_detail']=sha(detail)
    old=d/'engineering-attempt0'
    rep=(paths[2]/'LOCK.json').read_bytes()
    oldlock=(old/'original.lock.json').read_bytes()
    assert sha(rep)==json.loads((d/'host.lock.json').read_bytes())['rep_lock']
    assert sha(oldlock)==json.loads((old/'run/release.json').read_bytes())['host_lock']
    assert not (p/'LOCK.json').exists() and not (old/'host.lock.json').exists()
    (p/'LOCK.json').write_bytes(rep);(old/'host.lock.json').write_bytes(oldlock)
    summary=run(d,'host-independent/summarize_released.py',d.resolve())
    assert summary==expected
    out['v39_host_summary']=sha(summary)
    for d,n in zip(paths[4:],(40,41)):
        a=run(d,f'replay{n}.py')
        assert json.loads(a)['status']=='NO_GO'
        out[f'v{n}']=json.loads(a)
        tests=[f'test_audit{n}.py']+(['test_audit41_semantic.py'] if n==41 else [])
        for f in tests:
            run(d,f)
            out[f]='exit 0'
    return out

if __name__=='__main__':
    if not __debug__:raise RuntimeError("Assertions must be enabled")
    parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('root',type=Path)
    root=parser.parse_args().root.resolve()
    with tempfile.TemporaryDirectory(prefix='emf-replay-') as p:
        records=dict(theory=theoretical(root),historical=historical(root,Path(p)))
        print(json.dumps(records,indent=2,sort_keys=True))
