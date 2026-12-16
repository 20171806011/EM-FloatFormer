"""Deterministic interfaces-only smoke: one CPU; no training or private replay."""
import os
os.environ['OMP_NUM_THREADS']='1'
os.environ['OPENBLAS_NUM_THREADS']='1'
os.environ['CUDA_VISIBLE_DEVICES']=''
import numpy as np
import torch
from emf_connector import analytic,comparator49,comparator50,features40,routes,training,v39_soft

def main():
    torch.set_num_threads(1)
    g=np.random.default_rng(50)
    kz=g.integers(0,4,size=(3,192))
    def h(i,p):return v39_soft.Hyp(4,p,0.,0.,0.,0.,0.,v39_soft.PH[kz[i]],np.full(192,.01))
    physical=features40.features(((h(0,900.),),(h(1,4410.),)),main=True)
    late=features40.ref_features((h(0,0.),))
    X=physical.x.copy()[None,...];W=physical.w.copy()[None,...]
    M=comparator50.derive_v39_slot_mask(X,W)
    assert M.shape==(1,2,24) and M.sum(axis=(-1,-2))[0]==24
    alt=comparator50.derive_v39_slot_mask(X[:,::-1].copy(),W[:,::-1].copy())
    assert np.array_equal(M.reshape(1,2,2,12)[:,:,::-1],alt.reshape(1,2,2,12))
    Wf=torch.zeros(896,83); Wf[:83]=torch.eye(83)*.3
    Bf=torch.zeros(896)
    H=analytic.project(physical.x,physical.w,Wf,Bf)
    R=analytic.project(late.x,late.w,Wf,Bf)
    assert H.shape==(24,896) and R.shape==(12,896)
    assert analytic.read_pair(H,R,Wf,Bf)['membership']=='YES'
    with torch.no_grad():
        a=comparator49.Comparator49(); b=comparator50.Comparator50()
        mo=torch.from_numpy(M)
        assert all(torch.equal(a.state_dict()[k],b.state_dict()[k]) for k in a.state_dict())
        z1=a(H[None,...],R[None,...]); z2=b(H[None,...],R[None,...],slot_mask=mo)
        seal=b.seal_history(H[None,...],slot_mask=mo)
        assert torch.equal(z2,b.score_late(seal,R[None,...])) and not bool(seal.slot_weights[~mo].any())
        assert z1.shape==z2.shape==(1,3) and not bool(z1[...,2].view(torch.int32).any()) and not bool(z2[...,2].view(torch.int32).any())
        assert sum(p.numel() for p in b.parameters())==59569
    E={'S':torch.zeros(103,896),'D':torch.zeros(6,896),'Q':torch.zeros(18,896)}
    U=torch.zeros_like(H); G=torch.zeros(64,896)
    f=[routes.layout_one(H,U,G,R,E,m) for m in 'FNC']
    assert all(a.shape==(251,896) and all(d['R']==[221,233] for a,_,_,d in f) for a,_,_,d in f)
    assert torch.equal(f[0][0][103:127],H) and torch.equal(f[1][0][191:215],H) and not bool(f[2][0][103:215].any())
    assert routes.resolve_pair('NO','YES')=='Q'
    assert not routes.address_stage2_eligible(8,2,False)
    sc=torch.zeros((2,18,3))
    y=torch.arange(18).repeat(2,1)%3
    loss,diag=training.paired_ce_worst_margin(torch,sc,y)
    assert torch.allclose(loss,torch.log(torch.tensor(3.))+.5) and diag['root_worst_hinge'].tolist()==[1.,1.]
    print('PASS: fixed projection/readout, V46 routing, V49/V50 forward and paired objective (no training)')

if __name__=='__main__':main()

