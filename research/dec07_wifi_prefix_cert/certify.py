#!/usr/bin/env python3
import json,sys
from zipfile import ZipFile
import numpy as np
from cross import load_tampere,verify
from uji_pinned import cache,load,EXPECTED as UJI_HASH

def lower(k,a,b,a0,b0,ab,unread,remaining):
    """A fixed; B/overlaps array. ab is any unread intersection A and B."""
    ao=a-a0-ab
    bo=b-b0-ab
    no=unread-ao-bo-ab
    t_bo=np.minimum(remaining,bo)
    left=remaining-t_bo
    negative=(b<a)
    second=np.where(negative,ab,no)
    t_2=np.minimum(left,second)
    left=left-t_2
    t_3=np.minimum(left,np.where(negative,no,ab))
    t_ao=left-t_3
    both=np.where(negative,t_2,t_3)
    assert (t_ao<=ao).all()
    return (k+b)*a0-(k+a)*b0-(k+a)*t_bo+(b-a)*both+(k+b)*t_ao

def refs(q,ref,y,yq,eligible):
    R=cache(ref,16)!=100; sizes=R.sum(axis=1)
    order=np.argsort(np.where(q!=100,-q,300),axis=1,kind="stable")[:,:16]
    n=len(q); P=(4,8,12,16)
    flags=np.zeros((n,4,6),dtype=bool) # exact-ID, class, indep-ID, indep-class, actual-ID, actual-class
    full=np.full(n,-1)
    ends=np.zeros((n,2),dtype=np.int32) # lengths for exact ID and class schedules
    work=np.zeros((n,2),dtype=np.int32)
    answers=np.full((n,4),-1)
    allids=np.arange(len(ref))
    for i in range(n):
        oo=order[i][q[i,order[i]]!=100]; k=len(oo)
        e=eligible(i)
        ends[i]=k
        if not k: continue
        def select(ov):
            good=(ov>0)&e
            if not good.any(): return -1
            return int(np.argmax(np.where(good,ov/(k+sizes-ov),-1)))
        full[i]=select(R[:,oo].sum(axis=1))
        updated=[False,False]
        done=set()
        for j,p0 in enumerate(P):
            p=min(k,p0)
            pre=oo[:p]; m=k-p
            ov=R[:,pre].sum(axis=1)
            a=select(ov)
            answers[i,j]=a
            checks=np.array([False]*4)
            if a!=-1:
                if m==0:
                    checks[:]=True
                else:
                    unreadAB=(R[:,R[a]].sum(axis=1)-(R[:,pre[R[a,pre]]].sum(axis=1)))
                    w=lower(k,sizes[a],sizes,ov[a],ov,unreadAB,R.shape[1]-p,m)
                    indep=(k+sizes)*(ov[a]+max(0,m-(R.shape[1]-p-(sizes[a]-ov[a]))))-(k+sizes[a])*(ov+np.minimum(m,sizes-ov))
                    assert (w>=indep).all()
                    strict=(allids<a)
                    bad=(w<strict)&e
                    bad0=(indep<strict)&e
                    bad[a]=bad0[a]=False
                    other=y!=y[a]
                    checks[:]=[not bad.any(),not (bad&other).any(),not bad0.any(),not (bad0&other).any()]
                flags[i,j,4:]=[a==full[i],full[i]>=0 and y[a]==y[full[i]]]
            flags[i,j,:4]=checks
            assert not checks[0] or flags[i,j,4]
            assert not checks[1] or flags[i,j,5]
            if p not in done:
                done.add(p)
                for h in range(2):
                    if not updated[h]:
                        work[i,h]+=1
                        if checks[h] or m==0:
                            ends[i,h]=p; updated[h]=True
    out={"n":n,"mean_full_IDs":float(np.mean(np.minimum(16,(q!=100).sum(axis=1)))),
         "mean_policy_IDs_reference_class":ends.mean(axis=0).tolist(),
         "mean_policy_passes_reference_class":work.mean(axis=0).tolist(),
         "full_answers":int((full>=0).sum()),"full_physical_correct":int(((full>=0)&(y[np.maximum(full,0)]==yq)).sum()),
         "flags_legend":["exact_reference","sufficient_class","independent_reference","independent_class","actual_reference_agreement","actual_class_agreement"],
         "prefix":{}}
    for j,p in enumerate(P): 
        fr=flags[:,j,:].sum(axis=0).tolist()
        early=(np.minimum(16,(q!=100).sum(axis=1))>p)
        out["prefix"][p]={"all_flags":fr,"actually_shorter_n":int(early.sum()),
          "actually_shorter_flags":flags[early,j,:].sum(axis=0).tolist()}
    return out

def main(uji,tam):
    verify(uji,UJI_HASH)
    with ZipFile(uji) as ar: x,m=load(ar,"training"); z,t=load(ar,"validation")
    g=~np.isin(t[:,2],np.unique(m[:,2])); assert g.sum()==714
    u=refs(z[g],x,m[:,0]*10+m[:,1],t[g,0]*10+t[g,1],lambda _:np.ones(len(x),bool))
    xx,yy,d,_=load_tampere(tam)
    v=refs(xx,xx,yy,yy,lambda i:d!=d[i])
    print(json.dumps({"uji_unseen":u,"tampere_leave_device":v},indent=2))
if __name__=="__main__": main(*sys.argv[1:])
