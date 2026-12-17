from fractions import Fraction as F
from collections import defaultdict
from itertools import product
import json

def Lambda(A,W):return 1+sum(min(W,1<<t) for t in range(A))
def shape(A,W,Q):
    if A==0:return "degenerate",1,None
    if W<2*Q+2:return "scan",A+1,None
    w=1<<(min(W-Q,1<<(A-1)).bit_length()-1)
    h=w.bit_length()-1
    return "pipe",w*(A-h),w

def run(A,W,Q,labels):
    N=len(labels);kind,cap,w=shape(A,W,Q)
    assert N<=cap and max(labels)<Q
    widths=defaultdict(set);cuts=set()
    for x in range(N):
        state=("wait",) if kind=="pipe" else ("done",labels[0])
        for t in range(1,A+1):
            widths[t-1].add(state)
            if kind=="scan":
                if t<N:
                    cuts.add(t)
                    if x>=t:state=("done",labels[t])
            elif kind=="pipe" and state[0]=="wait":
                if (t-1)*w<N:
                    cut=min(t*w,N);cuts.add(cut)
                    if x<cut:
                        state=("active",0,0) if w>1 else ("done",labels[t-1])
            elif state[0]=="active":
                _,d,u=state
                born=t-d-1
                assert born>=1
                start=(born-1)*w
                length=w>>d
                cut=min(N,start+u*length+length//2);cuts.add(cut)
                v=2*u+int(x>=cut)
                if length==2: state=("done",labels[start+v])
                else:state=("active",d+1,v)
            widths[t].add(state)
        assert state==("done",labels[x])
    assert max(map(len,widths.values()))<=W
    assert len(cuts)<=Lambda(A,W)-1
    return dict(A=A,W=W,Q=Q,cells=N,max_states=max(map(len,widths.values())),
                cuts=len(cuts),cut_ceiling=Lambda(A,W)-1,kind=kind)

tests=[]
for A,W,Q in [(1,2,2),(7,2,2),(8,5,2),(8,8,2),(9,17,3),(8,64,2),(8,256,2)]:
    _,cap,_=shape(A,W,Q)
    tests.append(run(A,W,Q,[(i*i+i//3+1)%Q for i in range(cap)]))
for A,W in product(range(1,20),range(2,160)):
    assert 16*shape(A,W,2)[1]>=Lambda(A,W)

def desired(k,t):
    z=(k*t)%1
    return int(z<F(1,4) or z>F(3,4))
harmonic=[]
for j in range(8):
    k=73;a,b=F(j,8),F(j+1,8)
    C=[a]+[F(2*i+1,4*k) for i in range(2*k) if a<F(2*i+1,4*k)<b]+[b]
    labels=[desired(k,(x+y)/2) for x,y in zip(C,C[1:])]
    harmonic.append(run(10,8,2,labels))
print(json.dumps(dict(arbitrary_cell_tests=tests,harmonic_coarse_intervals=harmonic,
    capacity_constant_checks=19*158,
    startup_example=dict(A=10,W=1024,rough_cut_bound=10240,actual_cut_ceiling=1023)),
    indent=2))
