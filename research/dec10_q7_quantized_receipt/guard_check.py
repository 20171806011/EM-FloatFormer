"""Exercise negative checks on the synthetic pipeline, not on real files."""
import io
import json
from contextlib import redirect_stdout
from pathlib import Path
from tempfile import TemporaryDirectory

from bench import audit,commit,digest,fixture,read

def must_fail(fn,err,msg=None):
    try:
        with redirect_stdout(io.StringIO()):fn()
    except err as e:
        if msg is not None: assert msg in str(e),str(e)
        return
    raise AssertionError('admission guard unexpectedly passed')

def main():
    with TemporaryDirectory() as tmp:
        t=Path(tmp)
        fixture(t,256)
        cal=t/'cal.json'; blind=t/'blind.json'; truth=t/'audit.json'; pre=t/'commit.json'
        with redirect_stdout(io.StringIO()):commit(cal,blind,pre,.05)
        must_fail(lambda:audit(blind,truth,pre,'0'*64),ValueError,'mismatch')
        d=read(blind)
        r=d['trials'][0]
        r['copy']=True
        bad=t/'leaked.json'; bad.write_text(json.dumps(d))
        must_fail(lambda:commit(cal,bad,t/'leaked-commit.json',.05),AssertionError)
        r.pop('copy');r['witness_tick']+=1
        bad.write_text(json.dumps(d))
        must_fail(lambda:commit(cal,bad,t/'late-commit.json',.05),AssertionError)
        r['witness_tick']-=1
        r['witness_capture']=d['trials'][1]['witness_capture']
        bad.write_text(json.dumps(d))
        must_fail(lambda:commit(cal,bad,t/'recopied-commit.json',.05),ValueError,'unique witness')
        c=read(cal)
        for row in c['trials']:row['y']=row['s1']
        perfect=t/'perfect-cal.json';perfect.write_text(json.dumps(c))
        cm=t/'perfect-commit.json'
        with redirect_stdout(io.StringIO()):commit(perfect,blind,cm,.05)
        assert read(cm)['status'].startswith('ABSTAIN')
        b=read(truth)
        for rr in b['trials']:
            rr['copy']=True
        m=t/'wrong-label.json';m.write_text(json.dumps(b))
        must_fail(lambda:audit(blind,m,pre,digest(pre)),ValueError,'literal copy')
        print('PASS wrong precommit, leaked flag, mistimed witness, reused witness, perfect-candidate abstention, wrong copied label')
if __name__=='__main__':main()
