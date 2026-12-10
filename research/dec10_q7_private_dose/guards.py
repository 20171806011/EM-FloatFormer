"""Reject mislabeled synthetic path controls before any conclusions."""
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
from tempfile import TemporaryDirectory

from audit import adjudicate,commit,digest,fixture,emit,read
from fractions import Fraction

def reject(fn,cls):
    try:
        with redirect_stdout(StringIO()):fn()
    except cls:return
    raise AssertionError('negative control unexpectedly passed')

with TemporaryDirectory() as p:
    t=Path(p)
    fixture(t,2718202,512,'rare_loud',Fraction(1,8))
    plan=t/'plan.json'; b=t/'blind.json'; s=t/'sealed.json'; c=t/'commit.json'
    with redirect_stdout(StringIO()):commit(plan,b,c)
    token=digest(c)
    with redirect_stdout(StringIO()):adjudicate(plan,b,c,s,token)
    reject(lambda:adjudicate(plan,b,c,s,'f'*64),AssertionError)
    d=read(b);d['trials'][0]['copied']=True
    db=t/'leaked.json';emit(db,d)
    reject(lambda:commit(plan,db,t/'wrong-commit.json'),AssertionError)
    d=read(s)
    copied=next(row for row in d['trials'] if row['copied'])
    copied['true_private_flip']=True
    sb=t/'wrong-path.json';emit(sb,d)
    reject(lambda:adjudicate(plan,b,c,sb,token),ValueError)
    d=read(b);d['trials'][0]['j']=not d['trials'][0]['j']
    db=t/'changed-assignment.json';emit(db,d)
    reject(lambda:adjudicate(plan,db,c,s,token),AssertionError)
    d=read(s);d['trials'][0]['id']='another-parent-id'
    sb=t/'Wrong_ID.json';emit(sb,d)
    reject(lambda:adjudicate(plan,b,c,sb,token),AssertionError)
print('PASS wrong commitment, leaked route field, flip on copy branch, changed flag receipts, wrong sealed ID')
