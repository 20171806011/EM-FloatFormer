"""Variable KL allocation according to local counts of readers."""
from make_focus import *
from itertools import product
COST_LIST={'P':1,'AND':3,'andnot':1}
class Share(Market):
    def __init__(self,k,m,mask,eta=.22,ini=FOCUS,cv=REW,scale=1.,**kw):
        super().__init__(k,ini,cv,1.,m,**kw)
        self.extra=mask
        self.share=eta
        self.token=COST_LIST.get(k,0)
        self.cap=cv[0]-cv[1]
        self.assign(ini,cv,mask,eta)
    def assign(self,ini,cv,mask,eta):
        d=params(ini)[5]
        ht=(cv[0]-cv[1])
        self.Delta=ht*np.float64((self.mask&~self.word&mask)!=0)
        self.C+=self.Delta
        self.factor*=np.exp(-self.Delta/(1+d))
        self.prices=[]
        for i in range(self.m):
            b=1<<i
            # mask=1 for other positive users. A lone positive user gets eta.
            me=bool(self.token&b)
            shared=bool(mask&b)
            paying=(not me and shared) or (me and not shared)
            self.prices.append((int(me and not shared)*eta) + (1-eta*paying)/3*bool(b&self.M))
        self.parts0=parts_of(self.prices)
        self.parts1=[self.parts0]*self.L
def sample(ini=FOCUS,cv=REW,select=None,etas=(.2,),tol=7.e-9,options=None):
    if select is None:select=[('P',1),('AND',0),('AND',1),('AND',3),('andnot',1),('nor',3),('mux00',2),('mux00',6)]
    opts={}
    for k,m in select:
        for eta in etas:
            print(k,m,eta,end=' ',flush=True)
            vals=[]
            for mask in range(len(funcs()[k])):
                if mask&~(m|COST_LIST.get(k,0)):continue
                opts=(options or {}).get((k,m),{})
                o=Share(k,m,mask,eta,ini,cv,order=None if k[:3]!='mux' else [1,2,0],**opts).solve(tol)
                vals.append(o.v())
                print('%d:%.8f'%(mask,vals[-1]),end=' ',flush=True)
            print('min',min(vals),flush=True)
if __name__=='__main__':
    sample(etas=[.15,.3,.5])

