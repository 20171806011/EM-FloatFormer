#!/usr/bin/env python3
"""Synthetic one-round address fixture. Every Gaussian raw call is generated and charged.
Full iid content blocks and caches are instantiated before the query in the main
controls. Single-coordinate auxiliary controls use the exact fixed-bit marginal.
No external database, old waveform, truncation of observations, or empirical theorem.
"""
import argparse,itertools,json,math,platform
import numpy as np

SEED=2026113001

def schedule(length,delta=.25,nu=1.):
    n=length; stages=[]; ell=0
    while n>1:
        q=1+math.ceil(8*nu*nu*math.log(24*2**ell/delta))
        stages.append((n,q));n=(n+1)//2;ell+=1
    final=1+math.ceil(2*nu*nu*math.log(2/delta))
    return stages,final,sum(n*q for n,q in stages)+final

class PhysicalFixture:
    def __init__(self,address,target,nu,rng,leak=0.):
        self.address=address;self.target=target;self.nu=nu;self.rng=rng;self.leak=leak;self.raw=0
    def averages(self,windows,q):
        assert windows.shape[0]==len(self.address) and q>=1
        noise=self.rng.normal(size=(*windows.shape,q))
        self.raw+=noise.size
        means=((windows==self.address[:,None]).astype(float)+self.leak)*self.target[:,None]
        return means+self.nu*noise.mean(axis=-1)

def eliminate(fixture,windows,delta=.25):
    stages,final,budget=schedule(windows.shape[1],delta,fixture.nu)
    for n,q in stages:
        assert windows.shape[1]==n
        scores=np.abs(fixture.averages(windows,q))
        keep=(n+1)//2
        # Stable order fixes a measurable tie rule; exact ties have Gaussian probability zero.
        order=np.argsort(-scores,axis=1,kind='stable')[:,:keep]
        windows=np.take_along_axis(windows,order,axis=1)
    confirm=fixture.averages(windows,final)[:,0]
    return np.where(confirm>=0,1.,-1.),windows[:,0],budget

def coarse_run(N,M,b,trials,rng,delta=.25,nu=1.):
    # Table uses power-of-two N for equal groups; arbitrary N is audited separately.
    B=min(2**b,N);assert N%B==0;L=N//B
    errors=lost=raw=0
    for start in range(0,trials,64):
        n=min(64,trials-start);A=rng.integers(0,N,n)
        X=2*rng.integers(0,2,(n,M),dtype=np.int8)-1
        cache=A//L # sample-dependent message is committed before the query
        J=rng.integers(0,M,n);bit=X[np.arange(n),J]
        windows=cache[:,None]*L+np.arange(L)[None,:]
        field=PhysicalFixture(A,bit,nu,rng)
        pred,chosen,K=eliminate(field,windows,delta)
        errors+=int(np.count_nonzero(pred!=bit));lost+=int(np.count_nonzero(chosen!=A));raw+=field.raw
        assert field.raw==n*K
    stages,final,K=schedule(L,delta,nu)
    allowance=sum(6*math.exp(-q/(8*nu*nu)) for _,q in stages)+math.exp(-final/(2*nu*nu))
    bound=4*L*(2+8*nu*nu*math.log(48/delta))+2+2*nu*nu*math.log(2/delta)
    assert allowance<=delta and K<=bound
    err=errors/trials
    assert err<=delta+8*math.sqrt(max(err*(1-err),1/trials)/trials)
    return {'N':N,'M':M,'cache_bits':b,'group_size':L,'risk':err,'lost_true_window':lost/trials,
      'trials':trials,'raw_calls_per_trial':K,'raw_calls_total':raw,'phase_schedule':stages,
      'fresh_final_calls':final,'analytic_error_upper':allowance,'loose_error_target':delta,
      'deterministic_cost_upper':bound,'calls_divided_by_group_size':K/L}

def endpoint_controls(trials,rng,N=256,M=4096,K=8):
    rows=[]
    for name in ['address','blind','store_first_bits','full_content','refreshed_block']:
        errors=raw=0
        for start in range(0,trials,128):
            n=min(128,trials-start);A=rng.integers(0,N,n)
            X=2*rng.integers(0,2,(n,M),dtype=np.int8)-1
            if name in ['address','refreshed_block']:
                cache=A.copy();bits=8
            elif name=='store_first_bits':
                cache=X[:,:8].copy();bits=8
            elif name=='full_content':
                cache=X.copy();bits=M
            else:
                cache=None;bits=0
            # The query is drawn only after the persistent cache has been committed.
            J=rng.integers(0,M,n);old=X[np.arange(n),J]
            if name=='refreshed_block':
                Xnew=2*rng.integers(0,2,(n,M),dtype=np.int8)-1
                physical=Xnew[np.arange(n),J]
            else:
                physical=old
            field=PhysicalFixture(A,physical,1.,rng)
            if name in ['address','refreshed_block']:
                pred=np.where(field.averages(cache[:,None],K)[:,0]>=0,1.,-1.)
            elif name=='blind':
                ys=field.averages(np.broadcast_to(np.arange(K),(n,K)),1)
                chosen=np.argmax(abs(ys),axis=1);pred=np.where(ys[np.arange(n),chosen]>=0,1.,-1.)
            elif name=='store_first_bits':
                pred=np.where(J<8,cache[np.arange(n),np.minimum(J,7)],rng.choice([-1.,1.],n))
                field.averages(np.zeros((n,1),dtype=int),K) # SAME eight-call budget, all ignored
            else:
                pred=cache[np.arange(n),J]
            errors+=int(np.count_nonzero(pred!=old));raw+=field.raw
        rows.append({'protocol':name,'cache_bits':bits,'risk':errors/trials,'trials':trials,
          'raw_calls_total':raw,'raw_calls_per_trial':raw//trials,'N':N,'M':M})
    return rows

def false_positive_controls(trials,rng):
    rows=[];q=8
    for L in [1,16,256,4096]:
        err=wrong=raw=0
        for start in range(0,trials,32):
            n=min(32,trials-start);A=rng.integers(0,L,n);bit=rng.choice([-1.,1.],n)
            f=PhysicalFixture(A,bit,1.,rng)
            y=f.averages(np.broadcast_to(np.arange(L),(n,L)),q)
            chosen=np.argmax(abs(y),axis=1);pred=np.where(y[np.arange(n),chosen]>=0,1.,-1.)
            err+=int(np.count_nonzero(pred!=bit));wrong+=int(np.count_nonzero(chosen!=A));raw+=f.raw
        rows.append({'group_size':L,'fixed_reads_per_window':q,'risk':err/trials,'wrong_location':wrong/trials,
          'calls_per_trial':L*q,'raw_calls_total':raw,'trials':trials,
          'scope':'Failure control for one-shot max-absolute scan, not a lower for all decoders.'})
    return rows

def leakage_controls(trials,rng):
    rows=[];N=4096;K=128;M=4096
    for leak in [0.,.005,.2]:
        errors=raw=0
        for start in range(0,trials,128):
            n=min(128,trials-start);A=rng.integers(0,N,n);bit=rng.choice([-1.,1.],n)
            f=PhysicalFixture(A,bit,1.,rng,leak)
            pred=np.where(f.averages(np.zeros((n,1),dtype=int),K)[:,0]>=0,1.,-1.)
            errors+=int(np.count_nonzero(pred!=bit));raw+=f.raw
        lower=max(0,.5-K/N-math.sqrt(K)*leak/2)
        rows.append({'N':N,'M':M,'cache_bits':0,'calls_per_trial':K,'leakage':leak,'risk':errors/trials,
          'robust_lower':lower,'raw_calls_total':raw,'trials':trials})
    return rows

def finite_checks():
    N,M,B=3,2,2;states=2**M
    enc=np.array([[(mask>>i)&1 for i in range(N*states)] for mask in range(2**(N*states))],dtype=int).reshape(-1,N,states)
    maxhit=0.;checked=0
    for choices in itertools.product(range(N),repeat=B):
        chosen=np.array(choices)[enc]
        per_content=np.sum(chosen==np.arange(N)[None,:,None],axis=1)
        assert np.all(per_content<=B)
        maxhit=max(maxhit,float(per_content.mean(axis=1).max()/N));checked+=len(enc)
    xor=[]
    for a,x in itertools.product([0,1],repeat=2):
        c=a^x;miss=c!=a;assert miss==(x==1);xor.append({'A':a,'X1':x,'C':c,'miss':miss})
    M0=4;words=np.array(list(itertools.product([-1,1],repeat=M0)))
    best=1.
    for i,j in itertools.combinations_with_replacement(range(len(words)),2):
        distortion=np.minimum(np.mean(words!=words[i],axis=1),np.mean(words!=words[j],axis=1)).mean()
        best=min(best,float(distortion))
    assert best==5/16
    audits=[]
    for N0 in [1,2,3,5,37,257,4096]:
        for b in range(0,math.ceil(math.log2(N0))+3):
            B0=min(2**b,N0);L=math.ceil(N0/B0)
            for delta in [.25,1/16]:
                stages,final,K=schedule(L,delta)
                allowance=sum(6*math.exp(-q/8) for n,q in stages)+math.exp(-final/2)
                upper=4*L*(2+8*math.log(48/delta))+2+2*math.log(2/delta)
                assert K<=upper and allowance<=delta
                for ell,(n,q) in enumerate(stages):
                    assert n==math.ceil(L/2**ell) and n<=2*L/2**ell
                    assert q>=8*math.log(24*2**ell/delta)
                audits.append((N0,b,delta,L,K))
    return {'joint_encoder_checks':{'N':N,'M':M,'messages':B,'K':1,'all_encoders':len(enc),
       'path_maps':N**B,'encoder_path_pairs':checked,'max_hit':maxhit,'proved_upper':B/N},
      'xor_conditional_miss_counter':xor,'exact_zero_read_optimum':{'M':4,'bits':1,'error':best,
       'MGF_lower':.5-math.sqrt(math.log(2)/8)},
      'integer_budget_checks':len(audits),'budget_cases':audits,
      'scope':'Finite exhaustive/deterministic checks; general claims use written/Lean proofs.'}

def main():
    ap=argparse.ArgumentParser();ap.add_argument('--trials',type=int,default=4096);args=ap.parse_args()
    rng=np.random.default_rng(SEED)
    out={'status':'PASS','seed':SEED,'python':platform.python_version(),'numpy':np.__version__,
      'scope':'Synthetic Gaussian fixture; no physical recording or learned model experiment.',
      'finite_checks':finite_checks(),'coarse_address':[coarse_run(256,4096,b,args.trials,rng) for b in [0,2,4,8]],
      'same_eight_call_controls':endpoint_controls(args.trials,rng),
      'one_shot_false_positive_controls':false_positive_controls(min(args.trials,1024),rng),
      'crosstalk_controls':leakage_controls(args.trials,rng)}
    print(json.dumps(out,indent=2,sort_keys=True))
if __name__=='__main__':main()
