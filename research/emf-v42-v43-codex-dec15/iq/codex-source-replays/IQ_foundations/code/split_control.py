#!/usr/bin/env python3
"""Optional NumPy CPU rehearsal. No model import or training.
This is an explicitly synthetic 83-dimensional fixture, not V43. Independent
slot routing and the matched arm use the same fixed blocks, decoder and side
metadata. No labels or truth are accepted by the encoder or decoder functions.
All channel-specific solvers, including V39, are outside this file.
"""
import numpy as np
from math import atanh
import json
def check(condition,message):
    if not condition:raise ValueError(message)
def finite(x):
    a=np.asarray(x,dtype=np.float32)
    check(np.isfinite(a).all(),'nonfinite input')
    return a
def cast(y,mode):
    if mode=='cpu_f32':return y.copy()
    check(mode=='cpu_f32_then_bf16','unsupported mode')
    u=y.astype(np.float32,copy=True).view(np.uint32)
    rounded=(u+np.uint32(0x7fff)+((u >> 16)&np.uint32(1))) & np.uint32(0xffff0000)
    return rounded.view(np.float32)
def freeze(W,b,K):
    W=finite(W);b=finite(b)
    check(W.ndim==2 and b.shape==(len(W),),'weight dimensions')
    p,d=W.shape
    check(type(K)is int and 1<=K and p>=K*d,'not enough independent rows')
    blocks=np.array_split(np.arange(p),K)
    pinv=[];sv=[]
    for idx in blocks:
        M=W[idx].astype(np.float64)
        U,s,Vt=np.linalg.svd(M,full_matrices=False)
        check(s[-1]>max(M.shape)*np.finfo(np.float64).eps*s[0],'block rank insufficient')
        pinv.append((Vt.T/s)@U.T);sv.append((float(s[-1]),float(s[0])))
    return dict(W=W,b=b,blocks=blocks,left=pinv,singular_extremes=sv)
def route(setup,X,weight,mode):
    # P and K are fixed. We charge K float32 side values in both arms.
    # For this rehearsal, weight=0 means absent, not an omitted field.
    W,b,blocks=setup['W'],setup['b'],setup['blocks']
    K=len(blocks);d=W.shape[1]
    X=finite(X);a=finite(weight)
    check(X.shape==(K,d) and a.shape==(K,),'input dimensions')
    check((a>=0).all() and abs(float(np.sum(a,dtype=np.float64))-1)<1e-7,'invalid weights')
    active=np.flatnonzero(a>0)
    check(len(active)>0,'no active candidate')
    projected=np.float32(.13)*np.tanh(X@W.T+b)
    mixed=np.sum(a[:,None]*projected,axis=0,dtype=np.float32)
    separate=np.empty_like(mixed)
    for i,idx in enumerate(blocks):
        # Copy the singleton to the common view. Decode active blocks only.
        j=i if a[i]>0 else active[0]
        separate[idx]=projected[j,idx]
    return tuple((cast(y,mode),a.copy())for y in [mixed,separate])
def read(setup,observation):
    # Only the observable packet and previously frozen W,b and decoder.
    y,a=observation
    check(y.shape==setup['b'].shape and len(a)==len(setup['blocks']),'packet dimensions')
    out=[]
    for i,idx in enumerate(setup['blocks']):
        if a[i]==0:out.append(None);continue
        z=y[idx].astype(np.float64)/.13
        check(np.all(np.abs(z)<1),'saturation')
        out.append(setup['left'][i]@(np.arctanh(z)-setup['b'][idx]))
    return out
def artificial(d=83,p=896):
    # Two blocks, each column is observed in at least five rows. Relative
    # gains 1 and 2. The constant bias avoids odd-symmetry degeneracy.
    W=np.zeros((p,d),np.float32)
    for s,idx in enumerate(np.array_split(np.arange(p),2)):
        for j,i in enumerate(idx):W[i,j%d]=(1+s)*atanh(1/64)
    return freeze(W,np.full(p,atanh(.5)),2)
def run():
    model=artificial();m=model['W'];p,d=m.shape
    def xs(a,b):
        X=np.zeros((2,d),np.float32);X[:,0]=[a,b]
        return X
    z=[xs(0,2),xs(3,1)]
    out={}
    def accepted(grid,query):
        # Exercise an artificial membership task, no fitted threshold. The
        # permitted grid spacing on each coordinate is 1; tolerance is 1/2.
        return any(np.max(np.abs(v-query))<.5 for v in grid if v is not None)
    for mode in ['cpu_f32','cpu_f32_then_bf16']:
        controls=0
        for j in range(4):
            obs=route(model,xs(j,0),[1,0],mode)
            assert np.array_equal(obs[0][0],obs[1][0])
            for packet in obs:
                u=read(model,packet)[0]
                assert np.max(abs(u-xs(j,0)[0]))<.5
            controls+=1
        states=[route(model,v,[.25,.75],mode)for v in z]
        queries=route(model,xs(0,0),[1,0],mode)
        compare={}
        for arm,name in enumerate(['mixed','separate']):
            a0,a1=[item[arm]for item in states]
            collision=all(x.tobytes()==y.tobytes()for x,y in zip(a0,a1))
            grids=[read(model,r)for r in [a0,a1]];q=read(model,queries[arm])[0]
            predicted=[bool(accepted(g,q))for g in grids]
            recovered=sum(np.max(abs(u-x))<.5 for g,X in zip(grids,z) for u,x in zip(g,X))
            passed=sum(u==v for u,v in zip(predicted,[True,False]))
            assert predicted==([False,False]if arm==0 else[True,False])
            assert collision==(arm==0 and mode=='cpu_f32_then_bf16')
            assert int(recovered)==(1 if arm==0 else 4)
            compare[name]=dict(exact_complete_pair_collision=collision,
                reconstructed_candidates_within_half_unit=int(recovered),
                query_zero=predicted,paired_correct=passed==2)
        out[mode]=dict(singleton_controls_per_arm=controls,**compare)
    errors=[]
    for name,f in [
       ('rank',lambda:freeze(np.zeros((8,3)),np.zeros(8),2)),
       ('width',lambda:freeze(np.ones((5,3)),np.zeros(5),2)),
       ('weights',lambda:route(model,xs(0,1),[0,0],'cpu_f32')),
       ('saturation',lambda:read(model,(np.ones(p),np.array([1.,0.]))))]:
        try:f()
        except ValueError:errors.append(name)
        else:raise AssertionError(name)
    return dict(scope='invented diagonal repeated-row CPU fixture only, not V43 or a host run',
        input_dimension=d,output_dimension=p,active_candidate_cap=2,
        metadata='two additional float32 weights per observation, zero marks absence, charged in both arms',
        route_bytes_with_metadata={'cpu_f32':4*p+8,'cpu_f32_then_bf16':2*p+8},
        BF16_storage_caveat='BF16 rounded values simulated in float32 arrays, byte figure is for a packed representation only',
        excluded_from_packed_length='working arrays, decoder, parameters and control flow',
        fixture=out,expected_rejections=errors)
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions must be enabled')
    print(json.dumps(run(),indent=2,sort_keys=True))
