"""Legal substitutions in the oriented power norm bound."""
from make_focus import *
from itertools import product
from functools import lru_cache
@lru_cache(None)
def trees(n,left):
    a=np.arange(n)
    literals=[(a>>i)&1 for i in range(n.bit_length()-1) if (left>>i)&1]
    choices=[np.zeros(n,int),np.ones(n,int)]+literals+[1-x for x in literals]
    funs={tuple(z) for z in choices}
    funs.update(tuple(np.where(x==1,y,z)) for x,y,z in product(literals,choices,choices))
    return [(np.array(f),sum(any(f[j]!=f[j^b] for j in range(n)) for b in (1<<i for i in range(n.bit_length()-1)))) for f in sorted(funs)],choices
@lru_cache(None)
def surgery(n,allow_g=False,all_f=True,f0=()):
    k=n.bit_length()-1
    y=np.arange(n)
    rows=[];gw=[];fw=[];select=[]
    for s in range(n):
        left=n-1-s
        fs,ls=trees(n,left)
        old=[i for i in range(k) if s>>i&1]
        new=[i for i in range(k) if left>>i&1]
        for code in product(range(len(ls)),repeat=len(old)):
            w=sum(ls[z]<<j for z,j in zip(code,old)) if old else y*0
            hy=(y&s)==w
            for f,h in fs:
                if not all_f and not np.all(f==np.array(f0)[(y&left)|w]):continue
                for g in (product(range(5),repeat=len(new)) if allow_g else [[0]*len(new)]):
                    switch=sum(1<<j for z,j in zip(g,new) if z)
                    g0=sum(1<<j for z,j in zip(g,new) if z in (2,4))
                    g1=sum(1<<j for z,j in zip(g,new) if z in (2,3))
                    rows.append((s,sum(int(v)<<j for j,v in enumerate(f)),h,switch,g0,g1))
                    select.append(hy)
                    fw.append(f)
    return np.array(rows,int),np.array(select),np.array(fw)
class Surgery(Market):
    def __init__(self,k,ini=FOCUS,cv=REW,M=0,allow_g=False,all_f=True,**kw):
        super().__init__(k,ini,cv,1,M,**kw)
        self.params=params(ini)
        A,B,l,P,R,d,J,_=self.params
        self.initial=[((y&s)==w) for s,w in self.se for y in [np.arange(self.n)]]
        self.array=surgery(self.n,allow_g,all_f,tuple(self.f))
        rows,select,fw=self.array
        self.lk=[]
        for s,w in self.se:
            h=np.array(self.f)[(np.arange(self.n)&~s)|w]
            i=np.flatnonzero((rows[:,0]==s)&(rows[:,3]==0)&np.all(select==((np.arange(self.n)&s)==w),axis=1)&np.all(fw==h,axis=1))
            assert len(i)==1
            self.lk.append(i[0])
        self.dual=d**(d/(1+d))/(1+d)
    def features(self,ix):
        A,B,l,P,R,d,J,_=self.params
        rows,select,fw=self.array
        s,fn,h,sw,g0,g1=rows[ix].T
        y=np.arange(self.n)
        my=self.pc
        fvy=np.array(self.f)
        sel=select[ix]
        delta=np.array(self.credit)[h]-self.bon
        comp=(s|sw)[:,None]
        costs=J*my[s,None]+P*my[s[:,None]&y]+delta[:,None]
        V=np.empty((self.L,2,len(ix),self.n))
        for x in range(2):
            common=costs+l*((x^fvy)-(x^fw[ix]))-R*my[sw[:,None]&((g1 if x else g0)[:,None]^y)]
            for g in set(j[x] for j in self.pairs):
                D=common+R*my[comp&(g^y)]
                ind=[a for a,j in enumerate(self.pairs) if j[x]==g]
                V[ind,x]=sel*np.exp(D/(1+d))
        return V
    def append(self,p,ix,shared=None):
        A,B,l,P,R,d,J,_=self.params
        self.LK=ix
        V=self.features(ix)
        O=len(ix);L=self.L;n=self.n
        self.prog=p
        self.c=c=p.var() if shared is None else shared
        if shared is None:p.q[c]=-1
        self.t=t=p.var(O)
        self.z=z=p.logpair(self.count,n+1)
        self.eta=eta=p.var(L,2)
        self.D=D=p.var(L,2,O)
        self.H=H=p.var(L,2,O)
        self.makekl(p)
        self.rowy=iy=np.empty((L,2,n),int)
        for j,gpair in enumerate(self.pairs):
            for x,g in enumerate(gpair):
                for a,jj in enumerate(t):
                    p.row(0,[(H[j,x,a],1)])
                    p.row(0,[(jj,1)])
                    p.row(0,[(D[j,x,a],self.dual)])
                    p.cones.append(cb.PowerConeT(d/(1+d)))
                core=[(eta[j,x],1),(c,-1)]
                core+=[(z[cid,n,x],wt*A) for cid,wt in zip(self.index[j],self.weights)]
                p.ge(core+[(e,-1) for e in H[j,x]]+[(v,-1) for v in t],0)
                for y in range(n):
                    v0,cc=self.klrow(j,x,y)
                    v=[(eta[j,x],-1)]+v0
                    v+=[(z[cid,y,x],wt*B) for cid,wt in zip(self.index[j],self.weights)]
                    v+=[(a,w) for a,w in zip(D[j,x],V[j,x,:,y]) if w]
                    iy[j,x,y]=p.ge(v,l*self.err[x,y]+cc)
        return self
    def audit(self,w):
        A,B,l,P,R,d,J,_=self.params
        v=w['z']
        v=np.stack([-np.logaddexp(0,v),-np.logaddexp(0,-v)],axis=-1)
        zv=np.einsum('iqyx,q->ixy',v[self.index],self.weights)
        base=l*self.err[None,:,:]+A*zv[:,:,-1:]+B*zv[:,:,:-1]+self.kl(w)[0]
        t=w['t'];D=w['D']
        pen=d/(1+d)*D*(D/((1+d)*t))**(1/d)
        return (base+np.einsum('ixa,ixay->ixy',D,self.features(self.LK))).min(axis=2)-pen.sum(axis=2)-t.sum()
    def allscores(self,nb=256):
        d=self.params[5]
        pi=np.maximum(0,self.primal())
        pi/=pi.sum()
        marg=pi.sum(axis=2)
        cond=pi/np.maximum(marg[:,:,None],1.e-21)
        scores=np.zeros(len(self.array[0]))
        for i in range(0,len(scores),nb):
            inds=np.arange(i,min(len(scores),i+nb))
            v=self.features(inds)
            scores[inds]=np.einsum('ix,ixa->a',marg,np.einsum('ixy,ixay->ixa',cond,v)**(1+d))
        return scores
    def describe(self,i):
        s,f,h,sw,g0,g1=self.array[0][i]
        return (int(s),tuple(map(int,np.flatnonzero(self.array[1][i]))),int(f),int(sw),int(g0),int(g1))
    def iterate(self,tol=9.e-9,th=3.e-5,nnew=5,steps=15,verbose=1,slv='qdldl',ix=None):
        ix=self.lk if ix is None else ix
        for a in range(steps):
            p=Cones()
            self.append(p,ix)
            p.solve(tol=tol,solver=slv)
            score=self.allscores()
            order=[j for j in np.argsort(-score) if j not in ix and score[j]>1+th][:nnew]
            if verbose:print('iter',a,self.name,self.M,len(ix),self.v(),max(score),p.o.status,p.o.solve_time,[(self.describe(t),round(score[t],5)) for t in order[:2]],flush=True)
            if not order:break
            ix=ix+order
        if verbose>1:print('active',[(self.describe(i),round(t,6)) for i,t in zip(ix,self.witness()['t']) if t>1.e-5],flush=True)
        return self
if __name__=='__main__':
    for allow in (False,True):
        print('allow_g',allow,flush=True)
        for k,m in [('P',1),('AND',0),('AND',1),('AND',3),('andnot',1),('nor',3),('mux00',2),('mux00',6)]:
            o=Surgery(k,M=m,allow_g=allow,order=None if k[:3]!='mux' else [1,2,0]).iterate(verbose=2)

