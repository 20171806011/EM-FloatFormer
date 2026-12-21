"""Tree search for R304. Local gate indices from lexicographic truth tables."""
from functools import lru_cache
from itertools import product
from time import perf_counter
import numpy as np
import json,sys
q=.452635694307432
r=.283617917258345
P=1+q*q+2*q*r*r
a=(1+r)/2
b=(1-r)/2

@lru_cache(None)
def gates(m,full):
    u=np.arange(1<<m)
    bits=[(u>>j)&1 for j in range(m)]
    L=[u*0,u*0+1]+bits+[1-t for t in bits]
    ts=np.unique(np.stack([np.where(c,y,x) for c,x,y in product(bits,L,L)]),axis=0)
    ss=np.stack([np.any(ts!=ts[:,u^(1<<j)],axis=1) for j in range(m)],1)
    sup=ss@(1<<np.arange(m))
    ids=np.where((sup>0)&((ts[:,0]==0)|full))[0]
    return (1.-2*ts[ids]).copy(),ids,sup[ids],ss[ids].sum(1)
def tree(par,sib,anc,extras):
    n=len(par)
    kids=[[] for _ in range(n)]
    for i,j in enumerate(par):
        if i:
            assert 0<=j<i
            kids[j].append(i)
    groups=[];needs=[]
    for i in range(n):
        j=par[i]
        B=[i]+([j] if i else [])+kids[i]
        needs.append((1<<len(B))-2)
        if i and sib:B+=kids[j]
        if i and j and anc:B.append(par[j])
        for root,vs in extras:
            if i in vs:B.append(root)
        groups.append(list(dict.fromkeys(B)))
    for k in range(n):
        bag=[i for i in range(n) if k in groups[i]]
        assert len([i for i in bag if par[i] not in bag])==1
    return groups,kids,needs
def plan(fan):
    par=[-1];leaves=[0]
    for k in fan:
        new=[]
        for i in leaves:
            new+=list(range(len(par),len(par)+k))
            par+=[i]*k
        leaves=new
    return par
class Search:
 def __init__(self,par,sib=False,anc=False,extras=(),full=False,batch=8,seed=100):
    self.groups,self.kids,self.needs=tree(par,sib,anc,extras)
    self.par=par;self.n=len(par);self.h=batch
    self.rng=np.random.default_rng(seed)
    self.edges={};self.ct=0;self.masked=0;self.wins={};self.attempts=0
    self.items=[self.vertex(i,g,full) for i,g in enumerate(self.groups)]
    self.mix=np.zeros((self.n,self.h,2),int)
    self.triple=np.zeros((self.n,self.h),int)
    self.counts=np.zeros((self.n,self.h),int)
 def vertex(self,i,B,full):
    h=self.h;m=len(B);U=np.arange(1<<m);n=len(U)
    assert m<=8
    vec,ids,sup,sizes=gates(m,full)
    ix=lambda A:sum(((U>>B.index(t))&1)<<j for j,t in enumerate(A))
    for j in self.kids[i]+([self.par[i]] if i else []):
        C=sorted(set(B)&set(self.groups[j]))
        qx=ix(C);space=1<<(2*len(C))
        order=(qx[:,None]+(qx[None,:]<<len(C))).reshape(-1)
        self.edges[i,j]=(order,np.ones((h,space)),(order[None,:]+np.arange(h)[:,None]*space).reshape(-1))
    sign=1.-2*(U%2)
    hh=sign[:,None]*sign[None,:]
    w=q**((U[:,None]&1)+(U[None,:]&1))/P
    both=(sup[:,None]|sup[None,:])
    need=self.needs[i]
    cross=(both&need)==need
    matched=((sup[:,None]&sup[None,:])&1)!=0
    one=(both&1)!=0
    true=(sizes==3)
    masks=[cross&matched,cross&one,cross,np.ones_like(cross)]
    assert all(np.any(t) for t in masks)
    return n,vec,ids,sup,true,sign,hh,w,masks
 def cavity(self,i,skip=-1):
    n,vec,ids,sup,true,sgn,hh,w,masks=self.items[i]
    phi=np.broadcast_to(w,(self.h,n,n)).copy().reshape(self.h,-1)
    for j in self.kids[i]+([self.par[i]] if i else []):
        if j==skip:continue
        pos,_,_=self.edges[i,j]
        phi*=self.edges[j,i][1][:,pos]
    return phi.reshape(self.h,n,n)
 def send(self,i,j):
    n,vec,ids,sup,true,sgn,hh,w,masks=self.items[i]
    f,g=self.mix[i].T
    p=self.cavity(i,j)
    p*=a+b*sgn[None,:,None]*vec[f][:,None,:]
    p*=a+b*vec[g][:,:,None]*sgn[None,None,:]
    _,out,perm=self.edges[i,j]
    out[:]=np.bincount(perm,weights=p.reshape(-1)).reshape(out.shape)
 def value(self):
    i=0;n,vec,ids,sup,true,sgn,hh,w,masks=self.items[i]
    f,g=self.mix[i].T
    p=self.cavity(i)
    p*=a+b*sgn[None,:,None]*vec[f][:,None,:]
    p*=a+b*vec[g][:,:,None]*sgn[None,None,:]
    return p.sum((1,2))
 def improve(self,i,noise,mode,force):
    n,vec,ids,sup,true,sgn,hh,w,masks=self.items[i]
    p=self.cavity(i)
    nG=len(vec)
    # axis 1 is g and axis 2 is f
    C=(p@sgn)@vec.T
    D=(sgn@p)@vec.T
    value=(vec@(p*hh))@vec.T
    value*=b*b
    value+=a*b*C[:,:,None]
    value+=a*b*D[:,None,:]
    if noise:
        scale=p.sum((1,2))[:,None]*noise
        value+=self.rng.normal(size=C.shape)[:,:,None]*scale[:,:,None]
        value+=self.rng.normal(size=D.shape)[:,None,:]*scale[:,None,:]
    good=masks[mode]
    if force and any(true):
        good=good&(true[None,:]|true[:,None])
        if not np.any(good):good=masks[mode]
    value[:,~good]=-np.inf
    h=self.h
    j=value.reshape(h,-1).argmax(1)
    self.ct+=h*nG**2;self.masked+=h*int(good.sum())
    f,g=j%nG,j//nG
    self.mix[i,:,0]=f;self.mix[i,:,1]=g
    self.triple[i]=true[f].astype(int)+true[g]
    self.counts[i]=((sup[f]|sup[g])&self.needs[i])==self.needs[i]
 def run(self,loops,steps=14):
    rng=self.rng;n=self.n;h=self.h
    for turn in range(loops):
        for i in range(n):
            self.mix[i]=rng.integers(len(self.items[i][1]),size=(h,2))
        for i in range(n-1,0,-1):self.send(i,self.par[i])
        for k in range(steps):
            noise=.06*max(0,1-k/(steps-4))**2
            mode=0 if 'strong' in sys.argv else (turn%4 if k<steps-2 else (turn%4 if turn%2==0 else 3))
            def visit(i):
                self.improve(i,noise,mode,(turn%2==1 if 'strong' in sys.argv else (turn//4)%2==1) and k<steps-3)
                order=self.kids[i].copy()
                if k%2:order.reverse()
                for j in order:
                    self.send(i,j)
                    visit(j)
                    self.send(j,i)
                if order and k>=steps-3:self.improve(i,0.,mode,False)
            visit(0)
            z=self.value()
            self.attempts+=h
            tri=self.triple.sum(0);cover=self.counts.sum(0)==n
            for label,ok in enumerate([z>0,tri>0,cover&(tri*2>=n) if 'strong' in sys.argv else cover,cover&(tri>=n)]):
                if not ok.any():continue
                j=int(np.argmax(z*ok));v=float(z[j])
                if label not in self.wins or v>self.wins[label][0]+1.e-13:
                    best=[[int(self.items[i][2][w]) for w in self.mix[i,j]] for i in range(n)]
                    self.wins[label]=(v,best,int(tri[j]))
    return [self.ct,self.masked,self.attempts,self.wins]
def jobs56():
    return [
        (plan([2,2,2]),True,False,(),False,16,5612,224),
        (plan([3,2,2]),True,True,(),False,5,5613,96),
        (plan([2,2,2,2]),False,True,(),False,12,5614,144),
        (plan([3,3]),True,False,(),True,3,5615,32),
        (plan([2,2,2,2,2]),False,True,[(0,range(63))],False,6,5616,40),
        (plan([2,1,2,1]),True,True,(),False,12,5617,160),
        (plan([2,2,2]),True,True,(),True,5,5618,36),
        (plan([3,2]),True,True,[(0,range(10))],False,9,5619,112)]
def main():
    for idx,args in enumerate(jobs56()):
        if len(sys.argv)>1 and sys.argv[1].isdigit() and int(sys.argv[1])!=idx:continue
        start=perf_counter()
        S=Search(*args[:-1])
        out=S.run(1 if 'smoke' in sys.argv else args[-1]//(2 if 'strong' in sys.argv else 1))
        print("res",idx,len(S.par),round(perf_counter()-start,2),json.dumps(out,separators=(',',':')),flush=True)
if __name__=='__main__':main()
