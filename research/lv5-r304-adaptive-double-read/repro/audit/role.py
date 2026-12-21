"""Which role is the current root in each reciprocal decoder?"""
from share import *
from itertools import product
def role_info(pairs,roles,order):
    info=[tuple(() for pair in pairs)]
    for j in order:
        h=roles[j]
        n=order[:len(info)].count(j)
        def stage(a,b):
            A=a>>j&1;B=b>>j&1
            if h in 'L' or n==2:return A*2+B
            if h=='S':return A
            if h=='T':return B
            if h in '+-':return int(A!=B)
            return 0
        info.append(tuple(old+(stage(*pair),) for old,pair in zip(info[-1],pairs)))
    index={};ix=[]
    wt=[]
    for h,prefixes in enumerate(info):
        ix.append([index.setdefault(s,len(index)) for s in prefixes])
        wt.append(1/(h+1)-(1/(h+2) if h<len(order) else 0))
    return np.array(wt),np.array(ix).T,len(index)
def role_pairs(k,roles,pairs=None):
    n=len(funcs()[k])
    M=sum(1<<i for i,v in enumerate(roles) if v!='0')
    pairs=mutual_pairs(n,M) if pairs is None else pairs
    return [(a,b) for a,b in pairs if all((h!='+' or not ((a&~b)>>j&1)) and (h!='-' or not ((b&~a)>>j&1)) for j,h in enumerate(roles))]
def role_order(roles,order):
    return [j for j in order for _ in range(1 if roles[j]=='L' else 2)]
def shares(h,s=.28,x=.1):
    # average, activity surcharge for one branch only
    if h=='0':return 0,0
    if h=='L':return .5,0
    if h in 'ST':return s,0
    if h=='B':return min(s,(1-s)/2),0
    return (1-s)/2,x
class Role(Market):
    def __init__(self,k,roles,s=.28,s1=None,x=0.,ini=FOCUS,cv=REW,order=None,ro=None,pairs=None,**kw):
        m=sum(1<<i for i,v in enumerate(roles) if v!='0')
        self.roles=roles
        if order is None: order=([1,2,0] if len(roles)==3 else list(range(len(roles))))
        if ro is None:ro=role_order(roles,order)
        p=role_pairs(k,roles,pairs)
        super().__init__(k,ini,cv,1,m,pairs=p,order=order,**kw)
        self.weights,self.index,self.count=role_info(self.pairs,roles,ro)
        self.parts0=parts_of([shares(u,s)[0] for u in roles])
        self.parts1=[]
        if s1 is None:s1=s
        for a,b in p:
            weights=[]
            for j,role in enumerate(roles):
                h,l=shares(role,s1,x)
                weights.append(h+l*(2*((a^b)>>j&1)-1))
            self.parts1.append(parts_of(weights))
def sample_role(sets=None,cases0=None):
    if sets is None:sets=[(.3333333333333333,0),(.29,0),(.37,0),(.3333333333333333,.10),(.3333333333333333,-.1)]
    if cases0 is None:cases0=[('AND',['S0','T0','+0','-0','L0']),('mux00',['0S0','0+0','0L0','0SS','0++','0+S','0S+','0LL'])]
    for k,roles in cases0:
        for rl in roles:
            print(k,rl,end=' ',flush=True)
            for s,x in sets:
                o=Role(k,rl,s,x=x).solve()
                print('%.8f'%o.v(),end=' ',flush=True)
            print(flush=True)
if __name__=='__main__':sample_role()

