import itertools as it
from fractions import Fraction as F
import collections as C
import json

a=F(3,4)
early=list(it.product(range(2),range(2),range(2),range(8)))
def dot(a,b): return (a&b).bit_count()%2
def contrast(x,t):
    A,B,Cc,U=x
    return A^(B&Cc)^dot(U,t)

def core(enc,dec,ts,refkind='true'):
    out=[]
    for t in ts:
        err=F(0)
        for x,z,coin in it.product(early,range(2),range(2)):
            want=contrast(x,t)^z
            msg=enc(x,coin,t)
            ref_law=[(None,1-a)] + ([(z,a)] if refkind=='true' else [(0,a/2),(1,a/2)])
            for obs,p in ref_law:
                err+=p*(dec(msg,obs,t)!=want)/(4*len(early))
        out.append(err)
    return out

def common():
    all_t=list(range(8))
    residual=list(range(4,8))
    base=lambda x,c,t:contrast(x,4)
    def known(m,z,t): return 0 if z is None else m^z
    def post(m,z,t): return 0 if z is None else m[0]^dot(m[1],t&3)^z
    def signed_route(m,z,t): return 0 if z is None else m[1]^dot(m[0],t)^z
    def store_group(ls):
        def run(x,c,t):
            u=x[3]
            return (u,contrast(x,0)) if u in ls else (0,c)
        return run
    rs={
      'law_all_early_w1':core(lambda x,c,t:contrast(x,t),known,all_t),
      'law_one_early_no_late_w1':core(base,known,residual),
      'law_one_early_two_late_w1':core(lambda x,c,t:contrast(x,4)^((x[3]&1)&(x[3]>>1&1)),
                                     lambda m,z,t:0 if z is None else m^z^((t&1)&(t>>1&1)),residual),
      'law_one_early_two_late_w3':core(lambda x,c,t:(contrast(x,4),x[3]&3),post,residual),
      'law_no_early_routed_w3':core(store_group(range(4)),signed_route,all_t),
      'law_no_early_fixed_w3':core(store_group({0,1}),signed_route,all_t),
      'law_no_early_wrong_w3':core(store_group({0}),signed_route,all_t),
      'law_no_early_routed_w4':core(store_group(range(8)),signed_route,all_t),
      'law_no_early_routed_wrong_ref_w4':core(store_group(range(8)),signed_route,all_t,'wrong')
    }
    expects=[F(1,8),F(13,32),F(5,16),F(1,8),F(5,16),F(13,32),F(29,64),F(1,8),F(1,2)]
    for (name,vals),ex in zip(rs.items(),expects):
        assert sum(vals)/len(vals)==ex,(name,vals)
        if name!='law_one_early_no_late_w1': assert max(vals)==ex
    return {k:dict(pooled=sum(v)/len(v),worst=max(v),by_law=v) for k,v in rs.items()}

def partition():
    words=range(4)
    def dist(seal,j,wrong):
        counts=C.defaultdict(lambda:[F(0)]*4)
        for x in words:
            p=lambda x:0 if x in (0,j) else x
            calls=[(None,1-a)]+([(p(y),a/4) for y in words] if wrong else [(p(x),a)])
            for y,m in calls: counts[seal[x],y][x]+=m/4
        return 1-sum(map(max,counts.values()))
    encs=list(it.product(range(2),repeat=4))
    mat=min(max(dist(c,j,False) for j in (1,2,3)) for c in encs)
    drop=dist((0,)*4,1,False)
    wrong=min(max(dist(c,j,True) for j in (1,2,3)) for c in encs)
    assert (mat,drop/2,wrong)==(F(1,8),F(3,16),F(1,2))
    return dict(nonlinear=mat,mean_width_endpoint=drop/2,wrong=wrong)

def signed():
    raw=list(it.product(range(2),repeat=6))
    def f(x): return x[0]^(x[1]&x[2])
    def l(x,j): return x[3]^dot(j,x[4]+2*x[5])
    def risk(enc,j,wrong):
        d=C.defaultdict(lambda:[F(0),F(0)])
        for x in raw:
            r=l(x,j)
            stream=[(None,1-a)] + ([(0,a/2),(1,a/2)] if wrong else [(r,a)])
            for obs,p in stream: d[enc(x),obs][f(x)^r]+=p/64
        return sum(min(c) for c in d.values())
    affine=min(max(risk(lambda x,s=s:(sum(b*(s>>i&1) for i,b in enumerate(x))&1)^(s>>6),j,False)
                  for j in range(4)) for s in range(128))
    mat=max(risk(f,j,False) for j in range(4))
    decoy=max(risk(lambda x:f(x)^x[3]^(x[4]&x[5]),j,True) for j in range(4))
    assert (mat,affine,decoy)==(F(1,8),F(5,16),F(1,4))
    return dict(nonlinear=mat,best_affine=affine,optimized_equal_marginal_wrong=decoy)
def drift():
    T,D,n=12,3,2
    c=F(1,4); p=F(1,3); gamma=F(3,4)
    choices=[c*b+p*n*(1-F(2**b,2**n)) for b in range(n+1)]
    blind=T*(min(choices)-p*c*n)
    # Start empty; by tick t the true mode from t-D is visible.
    paths=[m for m in it.product(range(2),repeat=T) if sum(x!=y for x,y in zip(m,m[1:]))<=3]
    def pathcost(m):
        ans=F(0)
        for i,mode in enumerate(m):
            x=m[i-D] if i>=D else 0
            ans+=(c*n*x + gamma*n*mode*(1-x) - c*n*mode)
        return ans
    worst=max(map(pathcost,paths))
    assert blind==4 and worst==9 and len(paths)==464
    return dict(blind=blind,worst=worst,eligible_paths=len(paths),relaxed_escrow_peak=n*D)
if __name__=='__main__':
    print(json.dumps(dict(common=common(),partition=partition(),signed=signed(),drift=drift()),
          default=str,indent=2,sort_keys=True))
