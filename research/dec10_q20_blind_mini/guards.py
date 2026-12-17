"""Independent typed and receipt fault cases on the locked local panel."""
import argparse
from pathlib import Path
from tempfile import TemporaryDirectory
from physical import digest,jread,jwrite
from players import pre,close
from stage import view,checkfirst,require_first

def reject(fn,word):
    try:fn()
    except (TypeError,ValueError) as e:
        if word not in str(e):raise
    else:raise AssertionError('invalid request was admitted')

def main(p):
    u,wire=next(iter(jread(p/'wires.json')['wires'].items()))
    v=view(wire,'FUTURE')
    rejects=[]
    reject(lambda:pre(v|{'source_id':u},'cpu_budgeted'),'unexpected reader')
    rejects.append('provenance input leaks')
    reject(lambda:pre(v|{'wire':wire[:-4]+'01ff'},'cpu_budgeted'),'status')
    rejects.append('invalid reserved status')
    reject(lambda:pre(v|{'wire':wire[:-2]},'cpu_budgeted'),'width')
    rejects.append('extra/missing wire bytes')
    q=pre(v,'state_paid')
    reject(lambda:close(v,q,[{'address':'MATCH','bit':1},{'address':'CONTROL','bit':-1}],'state_paid'),'wrong-width')
    rejects.append('two deliveries')
    reject(lambda:close(v,q,{'address':'CONTROL','bit':-1},'state_paid'),'wrong-width')
    rejects.append('unselected read')
    old=view(wire,'A')
    op=pre(old,'cpu_budgeted')
    reject(lambda:checkfirst(op|{'choose':'MATCH'},'A'),'unoffered')
    rejects.append('unoffered old-task read')
    reject(lambda:require_first(p,'0'*64),'pre-read transcript')
    rejects.append('wrong precommit')
    with TemporaryDirectory() as d:
        t=Path(d)
        first=jread(p/'first.json')
        jwrite(t/'wires.json',jread(p/'wires.json')|{'edited':True})
        jwrite(t/'first.json',first)
        reject(lambda:require_first(t,digest(t/'first.json')),'pre-read transcript')
        rejects.append('changed frozen packet integrated hash')
    print('PASS '+', '.join(rejects))
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('out',type=Path);main(p.parse_args().out)
