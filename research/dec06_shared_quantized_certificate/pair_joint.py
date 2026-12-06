"""Reuse fixed anchor bytes to bound one shared perturbation."""
import json
from itertools import product
from pathlib import Path
import sys
import time
import numpy as np
P=Path(__file__).resolve().parent.parent/"dec06_quantized_phase_cache"
sys.path.insert(0,str(P))
from wire_replay import encode,records,FILES,CONDITION
OLD=json.loads((P/"results.json").read_text())

def local(x,a,b,e,shared):
    alpha=np.sum(x.conj()*a,axis=-1)
    beta=np.sum(x.conj()*b,axis=-1)
    A,B=np.abs(alpha),np.abs(beta)
    ca,cb=np.linalg.norm(a,axis=-1),np.linalg.norm(b,axis=-1)
    f=A-B
    R=e*(ca+cb)
    if not shared: return f-R,f+R
    ok=(A>1e-15)&(B>1e-15)
    C=np.linalg.norm(a*np.divide(alpha.conj(),A,out=np.zeros_like(alpha),where=ok)[...,None]
        -b*np.divide(beta.conj(),B,out=np.zeros_like(beta),where=ok)[...,None],axis=-1)
    s=e*C
    ra=np.divide((e*ca)**2,2*A,out=np.zeros_like(A),where=ok)
    rb=np.divide((e*cb)**2,2*B,out=np.zeros_like(B),where=ok)
    lo=f-np.where(ok,np.minimum(R,s+rb),R)
    hi=f+np.where(ok,np.minimum(R,s+ra),R)
    return lo,hi

def certify(x,a,b,e,shared):
    lo,hi=local(x,a,b,e,shared)
    return lo.sum(axis=(1,2))/4,hi.sum(axis=(1,2))/4

def sanity():
    u=np.array([1,.1]); a=np.array([1,0]); b=np.array([1,.01])
    l0,h0=local(u,a,b,np.array(.01),False)
    l,h=local(u,a,b,np.array(.01),True)
    assert l0<0<h0 and h<0 and abs(h-(-.00085))<1e-12
    rng=np.random.default_rng(202612061748)
    gen=lambda shape:rng.normal(size=shape)+1j*rng.normal(size=shape)
    u,a,b=gen((4096,4)),gen((4096,4)),gen((4096,4)); b[::2]=a[::2]+.05*b[::2]
    e=rng.random(4096)
    delta=gen((16,4096,4)); delta=delta/np.linalg.norm(delta,axis=-1)[...,None]*e[None,:,None]
    lo,hi=local(u,a,b,e,True)
    x=u+delta
    margin=abs(np.sum(x.conj()*a,axis=-1))-abs(np.sum(x.conj()*b,axis=-1))
    assert np.all(margin>=lo-1e-12) and np.all(margin<=hi+1e-12)
    return {"example_old_interval":[float(l0),float(h0)],"example_new_interval":[float(l),float(h)],
        "sampled_perturbations":65536}

def load(root):
    p=[]; z=[]; names=[]; anchors=[]
    root=Path(root)
    for r,j in product(FILES,range(1,17)):
        block,_=records(root/f"{r}-{j:02}.bin")
        if block: anchors.append(len(p)+len(block)//2)
        p += [x["pos-tachy"][:2] for x in block]
        z += [x["csi"].transpose(0,2,1) for x in block]
        names += [r]*len(block)
    p=np.stack(p); z=np.stack(z); names=np.array(names)
    enc={}
    for bit in (3,4,6):
        all=[encode(z[x],bit) for x in anchors]
        rec,_,tag,_,nbytes=zip(*all)
        enc[bit]=(np.stack(rec),np.stack(tag),nbytes[0])
    at={a:i for i,a in enumerate(anchors)}
    groups={}
    for gate,seed in ((.6,20261206160),(1.5,20261206161)):
        rng=np.random.default_rng(seed); rr={}
        for a in anchors:
            r=names[a]; d=np.linalg.norm(p-p[a],axis=1)
            for s in FILES:
                if s==r: continue
                b=np.flatnonzero((names==s)&(d<=gate)); c=np.flatnonzero((names==s)&(d>=2.5)&(d<=7))
                if not len(b) or not len(c): continue
                group=CONDITION[r] if CONDITION[r]==CONDITION[s] else "changed_wall"
                rr.setdefault(group,[]).append((a,rng.choice(b),rng.choice(c)))
        for group,tr in rr.items():
            a,b,c=np.asarray(tr).T; i=np.asarray([at[x] for x in a])
            groups[(str(gate),group)]=(a,b,c,i)
    return z,enc,groups,anchors

def run(data):
    z,enc,groups,_=data
    out={}
    for (gate,group),(a,b,c,i) in groups.items():
        near,far=z[b],z[c]
        full=(abs(np.sum(z[a].conj()*near,axis=-1))-abs(np.sum(z[a].conj()*far,axis=-1))).sum(axis=(1,2))/4
        base=OLD["cohorts"][gate][group]
        assert len(a)==base["n"] and (full>1e-6).sum()==base["full_near_first"]
        checks={}
        for bit,(rec,tag,nbytes) in enc.items():
            val=rec[i],near,far,tag[i]
            l0,h0=certify(*val,False); l,h=certify(*val,True)
            pad=1e-10
            assert np.all(l>=l0-pad) and np.all(h<=h0+pad)
            assert np.all(l<=full+pad) and np.all(h>=full-pad)
            def summary(l,h):
                pp,nn=l>pad,h< -pad
                assert np.all(full[pp]>0) and np.all(full[nn]<0)
                return {"certified":int(pp.sum()+nn.sum()),"near_first_certified":int(pp.sum()),
                        "mean_width":float(np.round(np.mean(h-l),9))}
            o,n=summary(l0,h0),summary(l,h)
            assert o["certified"]==base["bits"][str(bit)]["tagged"]["certified"]
            checks[bit]={"anchor_bytes":nbytes,"old":o,"new":n}
        out.setdefault(gate,{})[group]=dict(n=len(a),bits=checks)
    from exact_audit import audit
    return {"data":out,"synthetic":sanity(),"audit":audit(data)}

def benchmark(data):
    z,enc,groups,_=data
    a,b,c,i=groups[("1.5","changed_wall")]
    rec,tag,_=enc[4]
    val=rec[i],z[b],z[c],tag[i]
    stats=[]
    for _ in range(5):
        certify(*val,False);certify(*val,True)
    for t in range(31):
        d={}
        for arm in (False,True) if t%2==0 else (True,False):
            s=time.perf_counter_ns()
            certify(*val,arm)
            d["new" if arm else "old"]=(time.perf_counter_ns()-s)/1e6
        stats.append(d)
    return {k:dict(zip(("p25","median","p75"),np.quantile([s[k] for s in stats],[.25,.5,.75]).tolist()))
            for k in ("new","old")}

if __name__=="__main__":
    data=load(sys.argv[1])
    print(json.dumps(run(data),sort_keys=True,separators=(",",":")))
    if len(sys.argv)==3:
        Path(sys.argv[2]).write_text(json.dumps(benchmark(data),indent=2)+"\n")
