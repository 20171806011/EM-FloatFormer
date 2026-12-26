"""Small civilian toy. Exact enumeration of 256 sign pairs, no fitted parameters."""
from itertools import product
from functools import lru_cache
import json,math,random

N=4
# Each tuple is a binary basis (rows are 4-bit masks).
BASES=[(1,2,4,8),(1,3,4,12),(1,3,7,15),(3,6,12,8),
       (14,13,11,7),(1,2,5,10),(3,4,5,11),(1,3,5,9)]
# g(A,B) given by the four truth-table entries, index 2*A+B.
GATES={'x':12,'y':10,'p':6,'a':8,'l':4,'r':2,'o':14}
def bit(x,j):return x>>j&1
def trans(R,x):
    return sum(((v&x).bit_count()%2)<<i for i,v in enumerate(R))
def make_archives():
    seen=set()
    for R in BASES:
        T=[trans(R,x) for x in range(16)]
        assert len(set(T))==16,R
        funcs={g:[sum(((code>>(2*bit(T[x],j)+bit(T[y],j)))&1)<<j for j in range(4)) for x in range(16) for y in range(16)] for g,code in GATES.items()}
        for gs in product(GATES,repeat=4):
            raw=bytes(sum(funcs[g][j]&(1<<i) for i,g in enumerate(gs)) for j in range(256))
            # Distinct archive cell partitions only; relabeling is free.
            labels={};key=bytes(labels.setdefault(m,len(labels)) for m in raw)
            if key in seen:continue
            seen.add(key)
            yield R,''.join(gs),raw

def wt(x,y,num,den):
    j=(x^y).bit_count()
    if (num,den)==(5,16): return 4*num**j*(den-num)**(4-j)  # independent-flip control
    return 3*num**j*(den-num)**(4-j)+num**(4-j)*(den-num)**j

def evaluate(archives,num=1,den=8):
    """Batched integer Bayes DP for all directions, masks, depths."""
    import numpy as np
    
    C=np.array([[*k] for _,_,k in archives],dtype=np.int64)
    bits=np.arange(256,dtype=np.int64)
    x=bits//16;y=bits%16
    weights=np.array([wt(i,j,num,den) for i,j in zip(x.tolist(),y.tolist())])
    denom=16*den**4*8*4
    cost=np.zeros((len(archives),5),dtype=np.int64)
    for start in range(0,len(C),256):
        enc=C[start:start+256];n=len(enc)
        for target,obs in [(x,y),(y,x)]:
            idx=(np.arange(n)[:,None]*256+enc*16+obs).ravel()
            counts=[]
            # Last axis jointly holds 4 signed label sums and total weight.
            for score in [(1-2*((target>>j)&1))*weights for j in range(4)]+[weights]:
                counts.append(np.bincount(idx,weights=np.tile(score,n),minlength=n*256).astype(np.int64).reshape(n*16,16))
            # Exact despite bincount using a double accumulator. All inputs
            # are integers and absolute sums are smaller than 2**53.
            full=np.stack(counts,axis=-1)
            @lru_cache(None)
            def calculate(mask):
                # return exact count summaries and the best costs for remaining depths
                if mask==15:
                    stat=full
                    ans=(stat[:,:,4:]-np.abs(stat[:,:,:4]))//2
                    return stat,ans[None,...]
                depth=4-mask.bit_count()
                child=[]
                for j in range(4):
                    if mask&(1<<j):continue
                    s,t=calculate(mask|(1<<j))
                    m=1<<(mask&((1<<j)-1)).bit_count()
                    if not child:
                        stat=s.reshape(n*16,-1,2,m,5).sum(axis=2).reshape(n*16,-1,5)
                    child.append(t.reshape(depth,n*16,-1,2,m,4).sum(axis=3).reshape(depth,n*16,-1,4))
                ans=(stat[:,:,4:]-np.abs(stat[:,:,:4]))//2
                return stat,np.concatenate((ans[None,...],np.minimum.reduce(child)),axis=0)
            stat,out=calculate(0)
            assert np.all(stat.reshape(n,16,5)[:,:,4].sum(axis=1)*8==denom)
            cost[start:start+n]+=out.reshape(5,n,16,4).sum(axis=(2,3)).T
            calculate.cache_clear()
    return cost,denom

def continuous_check():
    rng=random.Random(3042026)
    # Known phase offsets used only to define this abstract sign task.
    pa=(.17,-.26);pb=(.40,.13)
    def sign_roundtrip(label,rotations):
        import cmath
        out=0
        for j,rot in enumerate(rotations):
            real=1-2*bit(label,2*j)
            imag=1-2*bit(label,2*j+1)
            unit=complex(real,imag)/math.sqrt(2)
            z=rng.uniform(.85,1.15)*unit*cmath.exp(1j*(rot+rng.uniform(-.09,.09)))
            z*=cmath.exp(-1j*rot)
            out|=int(z.real<0)<<(2*j)
            out|=int(z.imag<0)<<(2*j+1)
        return out
    for x in range(16):
        for y in range(16):
            assert sign_roundtrip(x,pa)==x and sign_roundtrip(y,pb)==y

def literal(raw,num,den):
    """Separate unbatched recursion for final selected archives."""
    rows=[]
    for m in range(16):
        states=[]
        for x,y in product(range(16),repeat=2):
            if raw[16*x+y]!=m:continue
            states.append((x,y,wt(x,y,num,den)))
        for side,i in product(range(2),range(4)):
            @lru_cache(None)
            def solve(sub,unread,k):
                masses=[sum(z[2] for z in sub if bit(z[side],i)==b0) for b0 in [0,1]]
                r=min(masses)
                if k and r:
                    for j in unread:
                        score=sum(solve(tuple(z for z in sub if bit(z[1-side],j)==v),tuple(u for u in unread if u!=j),k-1) for v in [0,1])
                        r=min(r,score)
                return r
            rows.append([solve(tuple(states),tuple(range(4)),k) for k in range(5)])
    return tuple(map(sum,zip(*rows)))

def analyze(A,num,den,zero_price=4,read_price=1):
    import numpy as np
    from fractions import Fraction as F
    C,W=evaluate(A,num,den)
    assert (C[:,1:]<=C[:,:-1]).all()
    assert W==16*den**4*8*4 and len(A)==19121
    def name(j):
        return dict(id=int(j),basis=list(A[j][0]),gates=A[j][1])
    R=zero_price*C[:,0]+read_price*C[:,4]
    L=zero_price*C[:,0]+read_price*C[:,1]
    x=R-R.min();y=L-L.min()
    keep=[];lowest=None
    for i in np.lexsort((y,x)):
        if lowest is None or y[i]<lowest:
            keep.append(int(i));lowest=y[i]
    assert len(keep) in (1,2)
    f,l=keep[0],keep[-1]
    if f==l:mix=F(1,1)
    else:mix=F(int(x[l]),int(x[l]+y[f]))
    def record(j):
        result=literal(A[j][2],num,den)
        assert result==tuple(C[j])
        return {**name(j),'numerators':list(result),'errors':[v/W for v in result],
                'full_objective':int(R[j])/((zero_price+read_price)*W),
                'local_objective':int(L[j])/((zero_price+read_price)*W)}
    curve=[(mix*int(i)+(1-mix)*int(j))/W for i,j in zip(C[f],C[l])]
    assert mix*int(y[f])==(1-mix)*int(x[l])
    return dict(family=len(A),profile_count=len(set(map(tuple,C))),num=num,den=den,
                denominator=W,zero_price=zero_price,read_price=read_price,
                pareto_representatives=keep,full=record(f),local=record(l),
                joint={'p_full':str(mix),'errors':[float(x) for x in curve],
                       'exact':[str(x) for x in curve],
                       'worst_regret':str(mix*int(y[f])/((zero_price+read_price)*W))})

def main():
    A=list(make_archives())
    continuous_check()
    result={'shared_halfturn':analyze(A,1,8),'independent_control':analyze(A,5,16)}
    body=json.dumps(result,indent=2)
    print(body)
    print('integer DP plus independent recursive check: PASS')
    return result

if __name__=='__main__':main()

