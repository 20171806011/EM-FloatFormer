"""Side-by-side arithmetic check of R304, Supplement 79.
Run with Python 3.10+ in the directory of the certificate, or pass its path.
"""
from fractions import Fraction as Q
from pathlib import Path
import hashlib
import json
import sys
import verify as first
import secondary as second

if not __debug__:
    raise RuntimeError('enable assertions')


def parameters():
    q,r,c = map(Q,first.PARAMS)
    assert 0<first.QL<=q<=first.QH<1 and 0<first.RL<=r<=first.RH<Q(1,2)
    assert 1+first.QH*first.RH<first.CL<=c<=first.CH
    assert first.CL**2<=1+first.QL**2+2*first.QL*first.RL**2
    assert 1+first.QH**2+2*first.QH*first.RH**2<=first.CH**2
    return q,r,c


def setup(cfg):
    assert first.S==second.S==10**11
    m = [Q(i,first.S) for i in cfg['master']]
    first.init_local(m,*parameters(),cfg['pairs'],2,4,1)
    second.init(cfg)


def one(job):
    key,name,rc,tag,data,variant,mask,inc,mode,rev,host,blocked = job
    nm,p,n,k,h = first.check_local(job)
    nm2,t,n2 = second.replay(job)
    assert name==nm==nm2 and n==n2 and h==len(data[1])
    # The sum of all multipliers is conservative, including the rows
    # that remain valid with no slack under a perturbation.
    mass = sum(v for _,v in data[1])
    return (name,p,t,n,k,h,mass)


def run_both(proof,workers=1,log=0):
    cfg = {k:v for k,v in proof.items() if k!='cases'}
    jobs = list(first.jobs(set(cfg['groups']),set(cfg['layout']),proof['cases']))
    assert len(jobs)==len({t[1] for t in jobs})==len(proof['cases'])==17782
    assert len(cfg['master'])==2179 and all(type(i)==int for i in cfg['master'])
    if workers<=1:
        setup(cfg)
        return list(map(one,jobs))
    import multiprocessing as mp
    output = []
    high = Q(-1)
    with mp.Pool(workers,initializer=setup,initargs=(cfg,)) as pool:
        for val in pool.imap(one,jobs,chunksize=16):
            output.append(val)
            high = max(high,val[1],val[2])
            if log and len(output)%log==0:
                print('comparisons',len(output),'peak so far',float(high),
                      file=sys.stderr,flush=True)
    return output


def report(proof,rows):
    assert len(rows)==len({r[0] for r in rows})==17782
    assert {r[0] for r in rows}==set(proof['cases'])
    S = first.S
    denom = S+proof['master'][1702]
    print('cases, states, probabilities, multipliers',len(rows),
          *[sum(x[i] for x in rows) for i in (3,4,5)])
    for k in (1,2):
        a = max(rows,key=lambda x:x[k])
        print(('primary','secondary')[k-1],'maximum',a[0],a[k],float(a[k]))
    error,name = max((abs(p-t),name) for name,p,t,*_ in rows)
    print('largest absolute difference',name,error,float(error))
    for gate in ('1.2.','2.2.','2.6.','2.8.','3.228.','3.78.'):
        part = [r for r in rows if r[0].startswith(gate)]
        value = max(max(r[1:3]) for r in part)
        print(gate,'cases',len(part),'states',sum(r[3] for r in part),
              'joint upper bound in units of 1e-12',-((-value*10**12)//1))
    # A compact deterministic fingerprint of all the per-case bounds.
    transcript = ''.join(' '.join(map(str,row))+'\n' for row in sorted(rows))
    print('table SHA-256',hashlib.sha256(transcript.encode('ascii')).hexdigest())
    assert max(max(p,t) for _,p,t,*_ in rows)<0
    print('PASS both arithmetic checks')
    # Auxiliary sensitivity calculation. A local expectation error u on
    # each row costs at most u * mass / denom on the normalized pressure.
    tol,nm = min((-(max(p,t)+Q(1,10**8))*denom/mass,name)
                 for name,p,t,n,k,h,mass in rows if mass>0)
    print('row tolerance for pressure -1e-8',nm,tol,float(tol))
    print('maximum sum of multipliers',Q(max(t[-1] for t in rows),S))
    assert all(max(p,t)<-Q(1,10**8) for _,p,t,*_ in rows)
    return tol


def canonical(proof):
    value = json.dumps(proof,sort_keys=True,separators=(',',':')).encode()
    print('canonical bytes and SHA-256',len(value),hashlib.sha256(value).hexdigest(),
          flush=True)


if __name__=='__main__':
    src = Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).parent
    workers = int(sys.argv[2]) if len(sys.argv)>2 else 1
    proof = first.open_proof(src)
    canonical(proof)
    report(proof,run_both(proof,workers,500))
