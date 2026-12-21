import sys
sys.path.extend(['../audit','../.numlib'])
from market import *
z=json.loads(open('../audit/market.out').read().strip().splitlines()[-1][5:])
ini,c,theta=unpack(z)
def get(name,M,w0=1/3,w1=None,w2=None,order=None,subset=None):
    o=Market(name,ini,c,theta,M,order=order,pairs=subset)
    if w1 is None: w1=w0
    if w2 is None: w2=w1
    def weights(a):return np.array([((w1 if a>>j&1 else w2) if M>>j&1 else 0.)for j in range(o.m)])
    o.parts0=parts_of(weights(0*1)*0+np.array([w0 if M>>j&1 else 0 for j in range(o.m)]))
    o.parts1=[parts_of(weights(a^b))for a,b in o.pairs]
    return o.solve(3.e-9)

from scipy.optimize import linprog
A,B,l,P,R,d,J,tgt=params(ini)
b=expit(-R/(1-B));sigma=1-2*b
def anti(k,M):
 if k=='0':
  x=expit(-l/(A+B));f=0.;D1=D2=0.
  score,g=single(z,('0',0))
 else:
  o=get(k,M)
  T=o.primal();T/=T.sum()
  x=T[:,1,:].sum()
  f=(T*np.array(o.f)[None,None,:]).sum()
  pm=T.sum(2)
  ys=(T@o.hits)/np.maximum(pm[:,:,None],1.e-30)
  tt=o.witness()['t']*np.exp(o.C[np.array(o.pairs)])*ys**(1+d)*pm[:,:,None]
  D1=np.sum(tt*(o.wts-b*o.sizes-sigma*o.pc[np.array(o.pairs)[:,:,None]&o.mask]))
  D2=0
  for (j,u,m),(v,i,w) in o.q1.items():
   D2+=w*np.sum(T[j,u]*(o.pc[np.arange(o.n)&m]-sigma*(o.pairs[j][u]&m).bit_count()-b*m.bit_count()))
  score,g=market_gradient(o)
 act=x-sigma*f-b
 for neg in [0,1]:
   yy=1-x if neg else x
   gg=np.r_[g[:8],(D1+D2+(act if neg else -act))/(P+l+R),(yy-d0-score)/(P+l+R)]
   yield score,gg
if __name__=='__main__':
 rows=[];labels=[]
 for k,M in [('0',0),('P',1),('AND',0),('AND',1),('AND',3),('nor',1),('nor',3),('andnot',1),('mux00',2),('mux00',6),('mux00',3),('mux01',3)]:
    vv=list(anti(k,M));rows+=vv;labels.extend([(k,M,i)for i in [0,1]])
    print(k,M,vv[0][0],flush=True)
 v=np.array([a for a,g in rows]);G=np.array([g for a,g in rows])
 for h in [.005,.03,.1,.2]:
    w=np.array([.1,.1,.8,.5,.8,.5,.5,.5,1.,.3])
    low=-h*w
    low[:8]=np.maximum(low[:8],-np.array(z[:8]))
    o=linprog(np.r_[np.zeros(10),-1],np.column_stack([-G,np.ones(len(v))]),v,
        bounds=list(zip(low,h*w))+[(0.,.08)],method='highs')
    print(h,o.x,[(lab,round(float(k),4))for lab,k in zip(labels,o.ineqlin.marginals) if abs(k)>.00001],flush=True)

