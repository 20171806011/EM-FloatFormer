"""Exact tagged stream and stopping witnesses. Python 3.10+, standard library only."""
from fractions import Fraction as F
from itertools import product
from random import Random
from math import log2,ceil
import json

def bit(w,i):return (w>>i)&1
P=F(1,100)
A=F(1,4)
DATA=[i for i in range(1,16) if i not in (1,2,4,8)]
def syn(z):
    c=0
    for i in range(1,16):
        if bit(z,i-1):c^=i
    return c
def project(z):
    s=syn(z)
    return z^(1<<(s-1)) if s else z
def pack(z):return sum(bit(z,i-1)<<k for k,i in enumerate(DATA))
def unpack(u):
    z=sum(bit(u,k)<<(i-1) for k,i in enumerate(DATA))
    return z|sum(bit(syn(z),j)<<((1<<j)-1) for j in range(4))
def write(v,mask):return pack(project(v^mask))
def restore(w,mask):return unpack(w)^mask

class Stream:
    def __init__(self,mask):
        self.mask=mask;self.blocks=[];self.buf=[];self.m=0
    def append(self,x):
        self.m+=1;self.buf.append(x)
        if len(self.buf)<15:return
        def record(i):
            return write(sum((bit(x,i)^bit(x,i+1))<<j for j,x in enumerate(self.buf)),self.mask)
        self.blocks.append(record(0)|(record(2)<<11));self.buf.clear()
    def width(self):
        return 15+22*len(self.blocks)+4*len(self.buf)+2*(self.m+1).bit_length()-1
    def decision(self,g,i,k):
        # g zero-based; return (probe, XOR correction, or exact constant if probe is None).
        b,r=divmod(g,15)
        if b==len(self.blocks):return None,bit(self.buf[r],i)
        if i!=k:return i,0
        u=(self.blocks[b]>>(11*(i//2)))&2047
        return i^1,bit(restore(u,self.mask),r)

def hamming():
    fixed=[0]*15;adaptive=0;counts=[0]*16
    for z in range(1<<15):
        w=project(z)
        assert syn(w)==0 and unpack(pack(w))==w and (w^z).bit_count()<=1
        counts[syn(z)]+=1
        # Each possible mask on the fixed all-zero history.
        e=restore(write(0,z),z)
        assert e==(z^w)
        for i in range(15):fixed[i]+=bit(e,i)
        stopping=next((i for i in range(15) if bit(e,i)),14)
        adaptive+=bit(e,stopping)
    N=1<<15
    assert counts==[N//16]*16 and fixed==[N//16]*15 and adaptive==N*15//16
    private=P+A*(1-2*P)*F(fixed[0],N)
    exposed=P+A*(1-2*P)*F(adaptive,N)
    assert private==F('0.0253125')<F('.035')<F('0.2396875')==exposed
    # Actual streaming code on variable prefixes; independent fixed reference comparison.
    rng=Random(24186);obs=[];s=Stream(rng.randrange(N));checks=0;width=[]
    for t in range(1,1215):
        obs.append(rng.randrange(16));s.append(obs[-1])
        if t>=1200:width.append(s.width());assert s.width()<2*t
        for g in {0,t-1,rng.randrange(t)}:
            for i,k in product(range(4),repeat=2):
                j,r=s.decision(g,i,k)
                b,pos=divmod(g,15);pair=2*(i//2)
                if 15*(b+1)>t:assert j is None and r==bit(obs[g],i)
                elif i!=k:assert j==i and r==0
                else:
                    v=sum((bit(x,pair)^bit(x,pair+1))<<a for a,x in enumerate(obs[15*b:15*(b+1)]))
                    assert j==(i^1) and r==bit(project(v^s.mask)^s.mask,pos)
                checks+=1
    # The specified fixed question schedule vs the exposed stopping rule.
    for sy in range(16):
        c=Stream((1<<(sy-1)) if sy else 0)
        for _ in range(1199):c.append(0)
        for g in range(15):
            c.append(0);j,r=c.decision(g,0,0)
            assert j==1
            if r or g==14:break
        assert r==int(sy!=0)
    return dict(all_masks=N,syndromes=counts,private_risk=str(private),exposed_risk=str(exposed),
                max_candidate_label_bits=max(width),stream_decisions=checks,asymptotic_rate='11/30')

def stopping():
    # Fractional hazard despite ties and correlated loss paths.
    alpha=F(2,7);weights=[alpha*(1-alpha)**t for t in range(7)];trials=0
    for theta in range(4):
        for seed in range(29):
            rng=Random(seed);alive=F(1);got=[]
            for t in range(7):
                losses=[F((rng.randrange(5)+theta+i)%5,4) for i in range(4*(t+1))]
                ordered=sorted(range(len(losses)),key=lambda j:(-losses[j],j))
                mass=alpha*len(losses)
                stops=[F(0)]*len(losses)
                for order,j in enumerate(ordered):stops[j]=min(1,max(F(0),mass-order))
                q=sum(stops,F(0))/len(stops)
                threshold=losses[ordered[ceil(mass)-1]]
                assert q==alpha and sum(l*a for l,a in zip(losses,stops))>=mass*threshold
                got.append(alive*q);alive*=1-q;trials+=1
            assert got==weights and sum(got)+alive==1
    return dict(paths_times=trials,hazard=str(alpha),final_residual=str(alive))

def nontransitive():
    # Hypergraph = triangle plus disjoint edge. Dual optimum (1/2,...,1/2);
    # primal (1/2,1/2,1/2,1). No transitive action needed.
    edges=((0,1),(1,2),(0,2),(3,4));w=[F(1,2)]*3+[F(1)];tau=F(5,2)
    assert sum(w)==tau and all(sum(z for z,E in zip(w,edges) if i in E)==1 for i in range(5))
    assert all(sum(F(1,2) for _ in E)==1 for E in edges)
    out=[]
    for b in range(1,5):
        left=set(product(range(5),repeat=b));boxes=[set(product(*e)) for e in product(edges,repeat=b)]
        count=0
        while left:
            best=max(boxes,key=lambda x:len(left&x));gain=len(left&best)
            assert gain*tau**b>=len(left)
            left-=best;count+=1
        assert tau**b<=count<=ceil((b*log2(5)+1)*float(tau)**b)
        out.append([b,count])
    return dict(tau=str(tau),greedy_counts=out)
if __name__=='__main__':
    print(json.dumps(dict(hamming=hamming(),hazard=stopping(),nontransitive=nontransitive()),indent=2))
